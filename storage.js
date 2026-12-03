/**
 * MyUang — storage.js
 * ---------------------------------------------------------------------------
 * Persistence layer: safe storage wrapper, seed data, load / normalise /
 * persist, market-cache cache, optional Supabase snapshot, JSON + CSV export.
 *
 *   Constants   STORAGE_KEY, MARKET_CACHE_KEY
 *   Storage     isStorageRestricted
 *   State       getBlankState, getDemoState, loadState, normalizeState, persistState
 *   Market      loadMarketCache, persistMarketCache, resolveMarketProxyUrl,
 *               refreshMarketQuotes
 *   Cloud       SupabaseSync (GoTrue auth + PostgREST sync), hydrateFromCloudPayload
 *
 * Persistence model (account-based): financial data lives in memory while the app
 * is open and is stored ONLY in the signed-in user's `myuang_user_data` row. The
 * device keeps just the auth session plus a few display prefs (theme, currency,
 * privacy mask, tour flags). A pre-account local save is read once for migration.
 *   Export      exportStateJSON, exportTransactionsCSV
 *
 * Money is whole-integer IDR everywhere; splits are basis points (10000 = 100%).
 * No DOM rendering and no toasts here: functions return result objects and
 * app.js decides what to tell the user.
 *
 * Restricted WebViews (content:// or file://): localStorage may throw or be
 * wiped between launches. Whenever the environment looks restricted, the state
 * JSON is also mirrored into `window.name`, which survives reloads of the same
 * browsing context, and is used as the fallback on load.
 */

import { getTodayISO, addDaysISO, diffDaysISO } from './engine.js';
import { createSeedMarketCache, hydrateTickerPrediction } from './predictor.js';

export const STORAGE_KEY = 'myuang_master_state_v1';
export const MARKET_CACHE_KEY = 'myuang_market_cache_v1';

const SCHEMA_VERSION = 1;
export const SUPABASE_SESSION_KEY = 'myuang_supabase_session_v1';
// Public project URL + publishable (anon-level) key: safe to ship in client code,
// row access is enforced by Row Level Security (see supabase/myuang_user_data.sql).
export const PREFS_KEY = 'myuang_prefs_v1';
const PREF_FIELDS = ['theme', 'currency', 'language', 'privacyMask', 'investTourSeen', 'starterSeen'];
// Internal backend config (never shown in the UI). Both values are public by design:
// row access is enforced by Row Level Security (see supabase/myuang_user_data.sql).
const SUPABASE_URL = 'https://hifyxklfdllwihiceiwm.supabase.co';
const SUPABASE_PUBLISHABLE_KEY = 'sb_publishable_g14Jsf9oM9XE2TuOaL20AA_AotmktTR';
const CLOUD_TABLE = 'myuang_user_data';
const CLOUD_PUSH_DEBOUNCE_MS = 1500;
const DEFAULT_FX_RATE_IDR = 16000;
const NAME_PREFIX = '__myuang__';
const SYNC_TIMEOUT_MS = 12000;
const PROJECTION_LEN = 91;

/* ------------------------------------------------------------------------ */
/* Small helpers                                                             */
/* ------------------------------------------------------------------------ */

const isObj = (v) => v !== null && typeof v === 'object' && !Array.isArray(v);
const clamp = (v, lo, hi) => Math.min(hi, Math.max(lo, v));
const ISO_RE = /^\d{4}-\d{2}-\d{2}$/;

function numOr(v, fallback) {
  if (v === null || v === undefined || v === '') return fallback;
  const n = Number(v);
  return Number.isFinite(n) ? n : fallback;
}

function genId(prefix) {
  return `${prefix}-${Date.now().toString(36)}${Math.random().toString(36).slice(2, 6)}`;
}

/* ------------------------------------------------------------------------ */
/* 1. Safe storage wrapper                                                   */
/* ------------------------------------------------------------------------ */

let probeResult = null;

function probeStorage() {
  if (probeResult) return probeResult;
  const proto = typeof location !== 'undefined' ? String(location.protocol) : '';
  const restrictedScheme = proto === 'file:' || proto === 'content:';
  let usable = false;
  try {
    const k = '__myuang_probe__';
    const v = String(Date.now());
    window.localStorage.setItem(k, v);
    usable = window.localStorage.getItem(k) === v;
    window.localStorage.removeItem(k);
  } catch (err) {
    usable = false;
  }
  probeResult = { usable, restricted: restrictedScheme || !usable };
  return probeResult;
}

/** True on content:// / file:// WebViews or whenever localStorage throws / does not read back. */
export function isStorageRestricted() {
  return probeStorage().restricted;
}

function readNameMirror() {
  try {
    const raw = typeof window !== 'undefined' ? String(window.name || '') : '';
    if (!raw.startsWith(NAME_PREFIX)) return {};
    const obj = JSON.parse(raw.slice(NAME_PREFIX.length));
    return isObj(obj) ? obj : {};
  } catch (err) {
    return {};
  }
}

function writeNameMirror(key, value) {
  try {
    const obj = readNameMirror();
    if (value === null) delete obj[key];
    else obj[key] = value;
    window.name = NAME_PREFIX + JSON.stringify(obj);
    return true;
  } catch (err) {
    return false;
  }
}

function safeGet(key) {
  let value = null;
  try {
    value = window.localStorage.getItem(key);
  } catch (err) {
    value = null;
  }
  if (value !== null && value !== undefined) return value;

  if ((key === STORAGE_KEY || key === PREFS_KEY) && isStorageRestricted()) {
    const mirrored = readNameMirror()[key];
    if (typeof mirrored === 'string' && mirrored) {
      try { window.localStorage.setItem(key, mirrored); } catch (err) { /* still blocked: fine */ }
      return mirrored;
    }
  }
  return null;
}

/** @returns {boolean} true when at least one store accepted the write */
function safeSet(key, value) {
  let stored = false;
  try {
    window.localStorage.setItem(key, value);
    stored = true;
  } catch (err) {
    stored = false;
  }
  if (key === PREFS_KEY && isStorageRestricted()) {
    stored = writeNameMirror(key, value) || stored;
  }
  return stored;
}

/* ------------------------------------------------------------------------ */
/* 2. Seed state                                                             */
/* ------------------------------------------------------------------------ */

/**
 * The rich demo dataset. Used ONLY when the user explicitly taps "Reset to Demo Data".
 * @param {object} [prefsFrom] state whose device display prefs should be carried over
 */
export function getDemoState(prefsFrom) {
  return withPrefs(buildDemoData(), prefsFrom);
}

/**
 * The default starting state: everything at 0 / empty (Rp 0). Used when signed out, after
 * Sign Out, for brand-new accounts, and for "Clear All Data".
 */
/**
 * Canonicalise a user-typed symbol for a chosen market.
 *   IDX    -> 'BBNI' / 'bbni.jk' => 'BBNI.JK', priced in IDR
 *   CRYPTO -> 'BTC-USD' / 'btc' => 'BTC', priced in USD
 *   US     -> as typed (upper-case), priced in USD; a typed '.JK' suffix still means IDX
 * Returns null for an empty/invalid symbol.
 */
export function normalizeAssetTicker(raw, market) {
  let t = String(raw === null || raw === undefined ? '' : raw).trim().toUpperCase().replace(/\s+/g, '');
  if (!t) return null;
  let m = market === 'IDX' || market === 'CRYPTO' ? market : 'US';
  if (m === 'US' && /\.JK$/.test(t)) m = 'IDX';
  if (m === 'IDX') t = `${t.replace(/\.JK$/, '')}.JK`;
  if (m === 'CRYPTO') t = t.replace(/-USDT?$/, '');
  if (!/^[A-Z0-9][A-Z0-9.\-^=]{0,19}$/.test(t) || (m === 'IDX' && t.length < 4)) return null;
  return { ticker: t, assetType: m, nativeCurrency: m === 'IDX' ? 'IDR' : 'USD' };
}

function cleanAssets(list) {
  const out = [];
  const seen = new Set();
  for (const a of Array.isArray(list) ? list : []) {
    if (!isObj(a) || !a.ticker) continue;
    const n = normalizeAssetTicker(a.ticker, a.assetType);
    if (!n || seen.has(n.ticker)) continue;
    seen.add(n.ticker);
    out.push({
      ticker: n.ticker,
      name: typeof a.name === 'string' ? a.name.slice(0, 60) : '',
      assetType: n.assetType,
      nativeCurrency: n.nativeCurrency,
      manualPrice: Math.max(0, numOr(a.manualPrice, 0)),
    });
  }
  return out;
}

export function getBlankState(prefsFrom) {
  const base = buildDemoData();
  const us = base.userSettings;
  us.liquidBalance = 0;
  us.lockedFloor = 0;
  us.monthlyIncome = 0;
  us.hourlyWage = 0;
  us.targetGoal = { dayOffset: 24, targetBalance: 0 };
  us.pinLocked = true;
  us.xp = 0;
  us.streakDays = 0;
  us.resistedCount = 0;
  us.noSpendDates = [];
  us.customHabits = [];
  us.lastNoSpendDate = '';
  us.assetPrefs = {};
  const blank = { ...base, transactions: [], wishlist: [], subscriptions: [], investmentTrades: [], assets: [], userSettings: us };
  return withPrefs(blank, prefsFrom);
}

function withPrefs(state, prefsFrom) {
  const src = prefsFrom && prefsFrom.userSettings ? prefsFrom.userSettings : null;
  if (src) {
    for (const k of PREF_FIELDS) {
      if (src[k] !== undefined) state.userSettings[k] = src[k];
    }
  }
  return state;
}

function buildDemoData() {
  const today = getTodayISO();
  const d = (off) => addDaysISO(today, off);

  return {
    schemaVersion: SCHEMA_VERSION,

    transactions: [
      { id: 'tx-1',  date: d(-26), title: 'Groceries & Fruit',         amount: 312000,  type: 'expense', category: 'Needs',  valueTag: null },
      { id: 'tx-2',  date: d(-24), title: 'Weekend Dinner Out',        amount: 245000,  type: 'expense', category: 'Wants',  valueTag: 'neutral' },
      { id: 'tx-3',  date: d(-22), title: 'Commute & Fuel',            amount: 88000,   type: 'expense', category: 'Needs',  valueTag: null },
      { id: 'tx-4',  date: d(-20), title: 'Game Top-Up',               amount: 79000,   type: 'expense', category: 'Wants',  valueTag: 'skip' },
      { id: 'tx-5',  date: d(-18), title: 'Electricity Token',         amount: 250000,  type: 'expense', category: 'Needs',  valueTag: null },
      { id: 'tx-6',  date: d(-16), title: 'Specialty Matcha & Pastry', amount: 56000,   type: 'expense', category: 'Wants',  valueTag: 'worth' },
      { id: 'tx-7',  date: d(-14), title: 'Groceries & Household',     amount: 365000,  type: 'expense', category: 'Needs',  valueTag: null },
      { id: 'tx-8',  date: d(-13), title: 'Impulse Gadget Case',       amount: 175000,  type: 'expense', category: 'Wants',  valueTag: 'skip' },
      { id: 'tx-9',  date: d(-11), title: 'Freelance Logo Gig',        amount: 850000,  type: 'income',  category: 'Income', valueTag: null },
      { id: 'tx-10', date: d(-10), title: 'Lunch & Coffee',            amount: 63000,   type: 'expense', category: 'Needs',  valueTag: null },
      { id: 'tx-11', date: d(-9),  title: 'Ride-Hailing',              amount: 74000,   type: 'expense', category: 'Needs',  valueTag: null },
      { id: 'tx-12', date: d(-8),  title: 'Monthly Salary',            amount: 9500000, type: 'income',  category: 'Income', valueTag: null },
      { id: 'tx-13', date: d(-6),  title: 'Weekend Brunch',            amount: 210000,  type: 'expense', category: 'Wants',  valueTag: 'neutral' },
      { id: 'tx-14', date: d(-5),  title: 'Pharmacy & Vitamins',       amount: 98000,   type: 'expense', category: 'Needs',  valueTag: null },
      { id: 'tx-15', date: d(-4),  title: 'Groceries & Fruit',         amount: 298000,  type: 'expense', category: 'Needs',  valueTag: null },
      { id: 'tx-16', date: d(-3),  title: 'QRIS Commute',              amount: 54000,   type: 'expense', category: 'Needs',  valueTag: null },
      { id: 'tx-17', date: d(-2),  title: 'Boba & Snacks',             amount: 42000,   type: 'expense', category: 'Wants',  valueTag: null },
      { id: 'tx-18', date: d(-1),  title: 'Lunch',                     amount: 48000,   type: 'expense', category: 'Needs',  valueTag: null },
    ],

    // targetDate is the source of truth; targetDays is re-derived on every load.
    wishlist: [
      { id: 'w-1', name: 'Ergonomic Desk Chair', cost: 1850000, targetDate: d(14), targetDays: 14, enabled: true },
      { id: 'w-2', name: 'Weekend Bali Flight',  cost: 2400000, targetDate: d(26), targetDays: 26, enabled: false },
      { id: 'w-3', name: 'Mechanical Keyboard',  cost: 1250000, targetDate: d(40), targetDays: 40, enabled: false },
    ],

    // kind: 'bill' (rent, utilities) | 'subscription' (optional services). Engine treats both as recurring.
    subscriptions: [
      { id: 's-1', name: 'Kost & Utilities',      monthlyCost: 2400000, billingDay: 1,  active: true, kind: 'bill' },
      { id: 's-2', name: 'Home Internet',         monthlyCost: 349000,  billingDay: 10, active: true, kind: 'bill' },
      { id: 's-3', name: 'Phone Data Plan',       monthlyCost: 98000,   billingDay: 18, active: true, kind: 'bill' },
      { id: 's-4', name: 'Cloud Storage & Music', monthlyCost: 119000,  billingDay: 6,  active: true, kind: 'subscription' },
      { id: 's-5', name: 'Gym Membership',        monthlyCost: 450000,  billingDay: 14, active: true, kind: 'subscription' },
      { id: 's-6', name: 'Streaming Bundle',      monthlyCost: 186000,  billingDay: 22, active: true, kind: 'subscription' },
    ],

    // units: IDX = shares (1 lot = 100 shares), US = whole shares, CRYPTO = satoshi (10^8 = 1 coin).
    // Tracked assets (unlimited). Holdings come from investmentTrades; target weights live in userSettings.assetPrefs.
    assets: [
      { ticker: 'BBCA.JK', name: 'Bank Central Asia', assetType: 'IDX',    nativeCurrency: 'IDR', manualPrice: 0 },
      { ticker: 'NVDA',    name: 'NVIDIA',            assetType: 'US',     nativeCurrency: 'USD', manualPrice: 0 },
      { ticker: 'BTC',     name: 'Bitcoin',           assetType: 'CRYPTO', nativeCurrency: 'USD', manualPrice: 0 },
    ],

    investmentTrades: [
      { id: 'tr-1', date: d(-70), action: 'BUY',  ticker: 'BBCA.JK', assetType: 'IDX',    units: 600,       pricePerUnitIDR: 9650,       feeIDR: 8685 },
      { id: 'tr-2', date: d(-60), action: 'BUY',  ticker: 'NVDA',    assetType: 'US',     units: 4,         pricePerUnitIDR: 2050000,    feeIDR: 12000 },
      { id: 'tr-3', date: d(-45), action: 'BUY',  ticker: 'BTC',     assetType: 'CRYPTO', units: 500000,    pricePerUnitIDR: 1380000000, feeIDR: 18000 },
      { id: 'tr-4', date: d(-20), action: 'SELL', ticker: 'BBCA.JK', assetType: 'IDX',    units: 100,       pricePerUnitIDR: 10050,      feeIDR: 2513 },
      { id: 'tr-5', date: d(-15), action: 'BUY',  ticker: 'BTC',     assetType: 'CRYPTO', units: 200000,    pricePerUnitIDR: 1455000000, feeIDR: 9000 },
    ],

    userSettings: {
      // Core money (whole IDR)
      liquidBalance: 11450000,
      lockedFloor: 6500000,
      monthlyIncome: 9500000,
      paydayDom: 25,
      paydayMode: 'dom',                   // 'dom' (day 1-31) | 'interval' (every N days)
      paydayIntervalDays: 30,
      paydayAnchorISO: '',                 // any known payday in the cycle ('' = N days from today)
      hourlyWage: 65000,

      // Basis points, always sum to 10000
      splitBps: { needs: 5000, wants: 3000, savings: 2000 },

      // Timeline
      horizonDays: 30,
      timelineViewMode: 'liquid',          // 'liquid' | 'networth'
      ghostEnabled: false,
      subStress: { pct: 0, targetId: 'all', startDate: '', endDate: '' }, // subscription stress test
      targetGoal: { dayOffset: 24, targetBalance: 10200000 },
      pinLocked: true,

      // Controlled daily spending (engine: mode 'auto' | 'capped')
      dailyCapConfig: { mode: 'auto', customDailyCapIDR: 0, weeklyNoSpendTarget: 0 },

      // Invest & Lab
      predictorConfig: { responsiveness: 0.18, horizonBias: 0.90, turbulenceFilter: 1.75 },
      assetPrefs: {
        'BBCA.JK': { targetAllocBps: 3000, includeInTimeline: true },
        NVDA:      { targetAllocBps: 3500, includeInTimeline: true },
        BTC:       { targetAllocBps: 3500, includeInTimeline: true },
      },

      // Display
      currency: 'IDR',                     // 'IDR' | 'USD'
      language: 'en',                      // 'en' | 'id' (display pref)
      theme: 'dark',                       // 'dark' | 'light'
      investTourSeen: false,               // Invest & Lab spotlight tour completed/skipped
      fxRateIDR: DEFAULT_FX_RATE_IDR,
      privacyMask: false,

      // Habits & rhythm
      customHabits: [],                    // [{ id, label, amount, category, type }]
      noSpendDates: [],                    // ISO dates the user claimed as no-spend
      lastNoSpendDate: '',
      xp: 0,
      streakDays: 0,
      resistedCount: 0,
      starterSeen: false,

      marketProxyUrl: '',

      // Account sync bookkeeping (in memory only; never part of the cloud payload)
      lastCloudSyncAt: null,
    },
  };
}

/* ------------------------------------------------------------------------ */
/* 3. Normalise / load / persist                                             */
/* ------------------------------------------------------------------------ */

function cleanList(list, fallback, accept, prefix) {
  if (!Array.isArray(list)) return fallback;
  return list
    .filter((row) => isObj(row) && accept(row))
    .map((row) => (row.id ? row : { ...row, id: genId(prefix) }));
}

function mergeSettings(seedUS, rawUS) {
  const raw = isObj(rawUS) ? rawUS : {};
  const out = { ...seedUS, ...raw };

  for (const key of ['splitBps', 'targetGoal', 'dailyCapConfig', 'predictorConfig']) {
    out[key] = { ...seedUS[key], ...(isObj(raw[key]) ? raw[key] : {}) };
  }

  out.assetPrefs = { ...seedUS.assetPrefs };
  if (isObj(raw.assetPrefs)) {
    for (const [ticker, pref] of Object.entries(raw.assetPrefs)) {
      if (isObj(pref)) out.assetPrefs[ticker] = { ...(seedUS.assetPrefs[ticker] || {}), ...pref };
    }
  }

  // Scalar sanity
  out.liquidBalance = Math.round(numOr(out.liquidBalance, seedUS.liquidBalance));
  out.lockedFloor = Math.max(0, Math.round(numOr(out.lockedFloor, seedUS.lockedFloor)));
  out.monthlyIncome = Math.max(0, Math.round(numOr(out.monthlyIncome, seedUS.monthlyIncome)));
  out.hourlyWage = Math.max(0, Math.round(numOr(out.hourlyWage, seedUS.hourlyWage)));
  out.paydayDom = clamp(Math.round(numOr(out.paydayDom, seedUS.paydayDom)), 1, 31);
  out.paydayMode = out.paydayMode === 'interval' ? 'interval' : 'dom';
  out.paydayIntervalDays = clamp(Math.round(numOr(out.paydayIntervalDays, 30)), 1, 3650);
  out.paydayAnchorISO = /^\d{4}-\d{2}-\d{2}$/.test(String(out.paydayAnchorISO || '')) ? out.paydayAnchorISO : '';
  out.horizonDays = [30, 60, 90].includes(Number(out.horizonDays)) ? Number(out.horizonDays) : 30;
  out.timelineViewMode = out.timelineViewMode === 'networth' ? 'networth' : 'liquid';
  out.currency = out.currency === 'USD' ? 'USD' : 'IDR';
  out.language = out.language === 'id' ? 'id' : 'en';
  out.theme = out.theme === 'light' ? 'light' : 'dark';
  out.fxRateIDR = numOr(out.fxRateIDR, 0) > 0 ? Number(out.fxRateIDR) : DEFAULT_FX_RATE_IDR;
  delete out.stressPct; // legacy global slider, replaced by subStress
  {
    const ss = isObj(out.subStress) ? out.subStress : {};
    const iso = (v) => (/^\d{4}-\d{2}-\d{2}$/.test(String(v || '')) ? v : '');
    out.subStress = {
      pct: clamp(Math.round(numOr(ss.pct, 0) * 100) / 100, -100, 1e7),
      targetId: typeof ss.targetId === 'string' && ss.targetId ? ss.targetId : 'all',
      startDate: iso(ss.startDate),
      endDate: iso(ss.endDate),
    };
  }
  out.ghostEnabled = !!out.ghostEnabled;
  out.pinLocked = !!out.pinLocked;
  out.privacyMask = !!out.privacyMask;
  out.starterSeen = !!out.starterSeen;
  out.investTourSeen = out.investTourSeen === true;

  // Split must be integer bps summing to exactly 10000, else fall back to seed
  const sp = out.splitBps;
  const parts = ['needs', 'wants', 'savings'].map((k) => Math.round(numOr(sp[k], NaN)));
  const splitOk = parts.every((n) => Number.isFinite(n) && n >= 0) && parts.reduce((a, n) => a + n, 0) === 10000;
  out.splitBps = splitOk
    ? { needs: parts[0], wants: parts[1], savings: parts[2] }
    : { ...seedUS.splitBps };

  // Goal pin
  out.targetGoal = {
    dayOffset: clamp(Math.round(numOr(out.targetGoal.dayOffset, 24)), 3, 90),
    targetBalance: Math.max(0, Math.round(numOr(out.targetGoal.targetBalance, 0))),
  };

  // Daily cap
  const cap = out.dailyCapConfig;
  out.dailyCapConfig = {
    mode: cap.mode === 'capped' ? 'capped' : 'auto',
    customDailyCapIDR: Math.max(0, Math.round(numOr(cap.customDailyCapIDR, 0))),
    weeklyNoSpendTarget: clamp(Math.round(numOr(cap.weeklyNoSpendTarget, 0)), 0, 5),
  };

  // Model workbench (ranges match predictor.js resolveParams)
  const pc = out.predictorConfig;
  out.predictorConfig = {
    responsiveness: clamp(numOr(pc.responsiveness, 0.18), 0.10, 0.30),
    horizonBias: clamp(numOr(pc.horizonBias, 0.90), 0.82, 0.96),
    turbulenceFilter: clamp(numOr(pc.turbulenceFilter, 1.75), 1.35, 2.10),
  };

  for (const [ticker, pref] of Object.entries(out.assetPrefs)) {
    out.assetPrefs[ticker] = {
      targetAllocBps: clamp(Math.round(numOr(pref.targetAllocBps, 0)), 0, 10000),
      includeInTimeline: pref.includeInTimeline !== false,
    };
  }

  out.customHabits = Array.isArray(out.customHabits)
    ? out.customHabits.filter((h) => isObj(h) && h.label && numOr(h.amount, 0) > 0)
    : [];
  out.noSpendDates = Array.isArray(out.noSpendDates)
    ? [...new Set(out.noSpendDates.filter((s) => ISO_RE.test(String(s))))]
    : [];
  out.lastNoSpendDate = ISO_RE.test(String(out.lastNoSpendDate)) ? out.lastNoSpendDate : '';
  out.xp = Math.max(0, Math.round(numOr(out.xp, 0)));
  out.streakDays = Math.max(0, Math.round(numOr(out.streakDays, 0)));
  out.resistedCount = Math.max(0, Math.round(numOr(out.resistedCount, 0)));
  out.marketProxyUrl = typeof out.marketProxyUrl === 'string' ? out.marketProxyUrl.trim() : '';
  // Retired developer settings from earlier phases: backend config is internal now
  delete out.supabase;
  delete out.supabaseUrl;
  delete out.supabaseAnonKey;
  delete out.cloudSyncEnabled;
  out.lastCloudSyncAt = typeof out.lastCloudSyncAt === 'string' && Number.isFinite(Date.parse(out.lastCloudSyncAt))
    ? out.lastCloudSyncAt
    : null;

  return out;
}

/**
 * Validate + complete any raw object (from storage, an import file, or a
 * backup wrapper) into a full state. Never throws; falls back to seed pieces.
 */
export function normalizeState(raw) {
  const seed = getBlankState();
  const parsed = isObj(raw) && isObj(raw.state) ? raw.state : raw;
  if (!isObj(parsed)) return seed;
  const today = getTodayISO();

  const transactions = cleanList(
    parsed.transactions,
    seed.transactions,
    (t) => ISO_RE.test(String(t.date)) && Number.isFinite(Number(t.amount)),
    'tx'
  ).map((t) => ({
    ...t,
    amount: Math.abs(Math.round(Number(t.amount))),
    type: t.type === 'income' ? 'income' : 'expense',
    category: t.type === 'income' ? 'Income' : (t.category === 'Wants' ? 'Wants' : 'Needs'),
    valueTag: ['worth', 'neutral', 'skip'].includes(t.valueTag) ? t.valueTag : null,
  }));

  const wishlist = cleanList(
    parsed.wishlist,
    seed.wishlist,
    (w) => w.name && numOr(w.cost, 0) > 0,
    'w'
  ).map((w) => {
    const next = { ...w, cost: Math.round(Number(w.cost)), enabled: !!w.enabled };
    if (ISO_RE.test(String(w.targetDate))) {
      const days = diffDaysISO(today, w.targetDate);
      next.targetDays = Number.isFinite(days) ? days : numOr(w.targetDays, 14);
    } else {
      next.targetDays = Math.round(numOr(w.targetDays, 14));
      next.targetDate = addDaysISO(today, next.targetDays);
    }
    // A date already in the past can't be simulated (engine would count it before payday forever)
    if (next.targetDays < 1) {
      next.enabled = false;
      next.expired = true;
    } else {
      delete next.expired;
    }
    return next;
  });

  const subscriptions = cleanList(
    parsed.subscriptions,
    seed.subscriptions,
    (s) => s.name && numOr(s.monthlyCost, 0) >= 0,
    's'
  ).map((s) => ({
    ...s,
    monthlyCost: Math.round(Number(s.monthlyCost)),
    billingDay: clamp(Math.round(numOr(s.billingDay, 1)), 1, 31),
    active: s.active !== false,
    disabledFromDate: /^\d{4}-\d{2}-\d{2}$/.test(String(s.disabledFromDate || '')) ? s.disabledFromDate : '',
    kind: s.kind === 'bill' ? 'bill' : 'subscription',
  }));

  const investmentTrades = cleanList(
    parsed.investmentTrades,
    seed.investmentTrades,
    (t) => t.ticker && ISO_RE.test(String(t.date)),
    'tr'
  ).map((t) => ({
    ...t,
    action: String(t.action).toUpperCase() === 'SELL' ? 'SELL' : 'BUY',
    units: Math.round(numOr(t.units, 0)),
    pricePerUnitIDR: Math.round(numOr(t.pricePerUnitIDR, 0)),
    feeIDR: Math.max(0, Math.round(numOr(t.feeIDR, 0))),
  }));

  // Tracked assets: explicit list, else (older saves) every traded / targeted ticker
  const userSettings = mergeSettings(seed.userSettings, parsed.userSettings);
  let assets;
  if (Array.isArray(parsed.assets)) {
    assets = cleanAssets(parsed.assets);
  } else {
    const legacy = [...investmentTrades.map((t) => ({ ticker: t.ticker, assetType: t.assetType })),
      ...Object.keys(userSettings.assetPrefs || {}).map((k) => ({ ticker: k, assetType: /\.JK$/.test(k) ? 'IDX' : ['BTC', 'ETH', 'SOL'].includes(k) ? 'CRYPTO' : 'US' }))];
    assets = cleanAssets(legacy);
  }
  // every traded ticker is a tracked asset, so a trade can never be orphaned
  for (const t of investmentTrades) {
    if (!assets.some((a) => a.ticker === t.ticker)) assets.push(...cleanAssets([{ ticker: t.ticker, assetType: t.assetType }]));
  }

  return {
    schemaVersion: SCHEMA_VERSION,
    transactions,
    wishlist,
    subscriptions,
    investmentTrades,
    assets,
    userSettings,
  };
}

function readPrefs() {
  try {
    const raw = safeGet(PREFS_KEY);
    const obj = raw ? JSON.parse(raw) : null;
    return isObj(obj) ? obj : {};
  } catch (err) {
    return {};
  }
}

function applyPrefs(state, prefs) {
  const us = state.userSettings;
  for (const k of PREF_FIELDS) {
    if (prefs[k] !== undefined) us[k] = prefs[k];
  }
  state.userSettings = mergeSettings(getBlankState().userSettings, us);
  return state;
}

/**
 * Starting state for this app session. Financial data is NOT loaded from this device (a new session starts blank, Rp 0):
 * it comes from the account (see SupabaseSync.pullCloudState). The only local source
 * is a pre-account save left by an older version, read once so it can be migrated to
 * the account on first sign-in. Display prefs are always applied.
 */
export function loadState() {
  let state = getBlankState();
  try {
    const raw = safeGet(STORAGE_KEY);
    if (raw) state = normalizeState(JSON.parse(raw));
  } catch (err) {
    state = getBlankState();
  }
  return applyPrefs(state, readPrefs());
}

/** True when an older version left a full local save on this device. */
export function hasLegacyLocalData() {
  try { return !!window.localStorage.getItem(STORAGE_KEY); } catch (err) { return false; }
}

/** Removes any pre-account local copy of the financial data (after it is safely in the account). */
export function clearLegacyLocalData() {
  try { window.localStorage.removeItem(STORAGE_KEY); } catch (err) { /* ignore */ }
  writeNameMirror(STORAGE_KEY, null);
}

/**
 * Stores display prefs on the device and schedules the account push. Financial data
 * is never written to this device.
 * @param {object} state
 * @param {{skipCloud?: boolean}} [opts] skipCloud: do not schedule a cloud push
 * @returns {boolean} true when the prefs reached a local store
 */
export function persistState(state, opts = {}) {
  const us = (state && state.userSettings) || {};
  const prefs = {};
  for (const k of PREF_FIELDS) prefs[k] = us[k];
  const ok = safeSet(PREFS_KEY, JSON.stringify(prefs));
  if (!opts.skipCloud) scheduleCloudAutoPush(state);
  return ok;
}

/* ------------------------------------------------------------------------ */
/* 4. Market cache                                                           */
/* ------------------------------------------------------------------------ */

function isValidCacheEntry(e) {
  return isObj(e)
    && Number.isFinite(Number(e.latestPriceIDR))
    && Array.isArray(e.projection90d)
    && e.projection90d.length === PROJECTION_LEN
    && isObj(e.backtest30d);
}

/**
 * Stored cache if valid, else the deterministic offline seed from predictor.js.
 * Stored entries win; any missing seed ticker is filled from the seed. If the
 * cache was saved under a different FX rate it is discarded (USD-native prices
 * would be stale), so the caller should refresh after changing FX.
 */
export function loadMarketCache(fxRateIDR = DEFAULT_FX_RATE_IDR) {
  const fx = numOr(fxRateIDR, 0) > 0 ? Number(fxRateIDR) : DEFAULT_FX_RATE_IDR;
  try {
    const raw = safeGet(MARKET_CACHE_KEY);
    if (raw) {
      const wrapped = JSON.parse(raw);
      const data = isObj(wrapped) && isObj(wrapped.data) ? wrapped.data : null;
      const storedFx = isObj(wrapped) ? numOr(wrapped.fxRateIDR, 0) : 0;
      const fxMatches = !storedFx || Math.abs(storedFx - fx) < 1e-9;
      if (data && fxMatches) {
        const valid = {};
        for (const [ticker, entry] of Object.entries(data)) {
          if (isValidCacheEntry(entry)) valid[ticker] = entry;
        }
        if (Object.keys(valid).length) {
          const seed = createSeedMarketCache(fx);
          return { ...seed, ...valid };
        }
      }
    }
  } catch (err) {
    /* corrupt cache: fall through to seed */
  }
  return createSeedMarketCache(fx);
}

/** @param {object} cache ticker -> hydrateTickerPrediction() result @param {number} [fxRateIDR] */
export function persistMarketCache(cache, fxRateIDR) {
  try {
    const payload = {
      v: SCHEMA_VERSION,
      savedAt: new Date().toISOString(),
      fxRateIDR: numOr(fxRateIDR, 0) > 0 ? Number(fxRateIDR) : null,
      data: cache,
    };
    return safeSet(MARKET_CACHE_KEY, JSON.stringify(payload));
  } catch (err) {
    return false;
  }
}

/** In-memory quote cache: unchanged symbols are not re-fetched inside the TTL window. */
export const QUOTE_CACHE_TTL_MS = 5 * 60 * 1000;
const QUOTE_CACHE = new Map();
export function clearQuoteCache() { QUOTE_CACHE.clear(); }
export function getQuoteCacheSize() { return QUOTE_CACHE.size; }

/** Market-proxy Edge Function on the account backend (an explicit `marketProxyUrl` setting still wins). */
export function resolveMarketProxyUrl(state) {
  const us = state && state.userSettings;
  const explicit = us && typeof us.marketProxyUrl === 'string' ? us.marketProxyUrl.trim() : '';
  if (explicit) return explicit.replace(/\/+$/, '');
  return `${SUPABASE_URL}/functions/v1/market-proxy`;
}

function isAllowedEndpointUrl(url) {
  return /^https:\/\//i.test(url) || /^http:\/\/(localhost|127\.0\.0\.1)(:\d+)?(\/|$)/i.test(url);
}

/**
 * Fetches live daily closes (Yahoo Finance global + .JK, Binance for crypto, optional
 * Twelve Data fallback inside the proxy) via the market-proxy Edge Function for every
 * tracked asset and traded ticker (or `opts.tickers`). Symbols fetched less than
 * QUOTE_CACHE_TTL_MS ago are served from the in-memory cache (`opts.force` bypasses it).
 * Prices convert to IDR via `fxRateIDR`, `hydrateTickerPrediction()` runs, and the
 * market cache persists. A symbol that is offline / rate-limited is counted in `failed`
 * and its previous cache entry is left untouched (app falls back to the manual price).
 * Never throws.
 */
export async function refreshMarketQuotes(state, marketCache = {}, opts = {}) {
  const us = state && state.userSettings ? state.userSettings : {};
  const prevFx = numOr(us.fxRateIDR, 0) > 0 ? Number(us.fxRateIDR) : DEFAULT_FX_RATE_IDR;
  const nextCache = isObj(marketCache) ? { ...marketCache } : {};
  const proxyUrl = resolveMarketProxyUrl(state);

  if (!proxyUrl) {
    return {
      ok: false,
      updated: 0,
      failed: 0,
      fxRateIDR: prevFx,
      marketCache: nextCache,
      message: 'Market data is unavailable right now',
    };
  }
  if (!isAllowedEndpointUrl(proxyUrl)) {
    return {
      ok: false,
      updated: 0,
      failed: 0,
      fxRateIDR: prevFx,
      marketCache: nextCache,
      message: 'Market data source is invalid',
    };
  }

  let tickerList;
  if (Array.isArray(opts.tickers) && opts.tickers.length) {
    tickerList = [...new Set(opts.tickers.map((t) => String(t || '').trim().toUpperCase()).filter(Boolean))];
  } else {
    const heldSet = new Set();
    for (const a of state && Array.isArray(state.assets) ? state.assets : []) {
      if (a && a.ticker) heldSet.add(String(a.ticker).trim().toUpperCase());
    }
    const trades = state && Array.isArray(state.investmentTrades) ? state.investmentTrades : [];
    for (const tr of trades) {
      if (tr && tr.ticker) heldSet.add(String(tr.ticker).trim().toUpperCase());
    }
    tickerList = Array.from(heldSet);
  }

  const headers = proxyUrl.startsWith(SUPABASE_URL)
    ? { apikey: SUPABASE_PUBLISHABLE_KEY, Authorization: `Bearer ${SUPABASE_PUBLISHABLE_KEY}` }
    : {};

  const assetOf = (ticker) => ((state && state.assets) || []).find((a) => a && a.ticker === ticker) || null;
  // Crypto is requested as BASE-USD so the proxy can classify custom coins too
  const proxySymbol = (ticker) => {
    const a = assetOf(ticker);
    const crypto = a ? a.assetType === 'CRYPTO' : false;
    return crypto && !/-USD$/.test(ticker) ? `${ticker}-USD` : ticker;
  };
  const stats = { fetched: 0, fromCache: 0 };

  const fetchOne = async (ticker) => {
    const hit = QUOTE_CACHE.get(ticker);
    if (!opts.force && hit && Date.now() - hit.at < QUOTE_CACHE_TTL_MS) {
      stats.fromCache++;
      return hit.item;
    }
    stats.fetched++;
    const item = await fetchFresh(ticker);
    if (item) QUOTE_CACHE.set(ticker, { at: Date.now(), item });
    return item;
  };

  const fetchFresh = async (ticker) => {
    const ctrl = typeof AbortController !== 'undefined' ? new AbortController() : null;
    const timer = ctrl ? setTimeout(() => ctrl.abort(), SYNC_TIMEOUT_MS) : null;
    try {
      const sep = proxyUrl.includes('?') ? '&' : '?';
      const res = await fetch(`${proxyUrl}${sep}ticker=${encodeURIComponent(proxySymbol(ticker))}`, {
        method: 'GET',
        signal: ctrl ? ctrl.signal : undefined,
        headers,
      });
      if (!res.ok) return null;
      const data = await res.json();
      if (!data || !data.ok || !Array.isArray(data.dailyCloses) || !data.dailyCloses.length) return null;
      const closes = data.dailyCloses
        .filter((r) => r && typeof r.date === 'string' && Number.isFinite(Number(r.close)) && Number(r.close) > 0)
        .map((r) => ({ date: r.date, close: Number(r.close) }));
      if (!closes.length) return null;
      return {
        ticker, // keyed by the app's own symbol (the proxy may echo BASE-USD)
        assetType: (assetOf(ticker) && assetOf(ticker).assetType) || data.assetType || (/\.JK$/i.test(ticker) ? 'IDX' : 'US'),
        nativeCurrency: String(data.nativeCurrency || 'USD').toUpperCase() === 'IDR' ? 'IDR' : 'USD',
        fxRateIDR: numOr(data.fxRateIDR, 0),
        dailyCloses: closes,
      };
    } catch (err) {
      return null;
    } finally {
      if (timer) clearTimeout(timer);
    }
  };

  if (!tickerList.length) {
    return { ok: false, updated: 0, failed: 0, fetched: 0, fromCache: 0, fxRateIDR: prevFx, marketCache: nextCache, message: 'Add an asset first to fetch prices' };
  }
  const settled = await Promise.all(tickerList.map(fetchOne));
  let nextFx = prevFx;
  for (const item of settled) {
    if (item && item.fxRateIDR > 0) {
      nextFx = item.fxRateIDR;
    }
  }

  if (state && state.userSettings) {
    state.userSettings.fxRateIDR = nextFx;
  }

  const predictorConfig = us.predictorConfig;
  let updated = 0;
  let failed = 0;

  for (const item of settled) {
    if (!item) {
      failed++;
      continue;
    }
    const hydrated = hydrateTickerPrediction(
      item.ticker,
      item.assetType,
      item.nativeCurrency,
      item.dailyCloses,
      nextFx,
      predictorConfig
    );
    nextCache[item.ticker] = {
      ...hydrated,
      source: 'live',
      dailyCloses: item.dailyCloses,
    };
    updated++;
  }

  // Re-hydrate any other cached live USD entries if the FX rate changed
  if (updated > 0 && Math.abs(nextFx - prevFx) > 1e-9) {
    const refreshedSet = new Set(settled.filter(Boolean).map((x) => x.ticker));
    for (const [t, entry] of Object.entries(nextCache)) {
      if (refreshedSet.has(t) || !isObj(entry) || !Array.isArray(entry.dailyCloses) || !entry.dailyCloses.length) continue;
      if (entry.nativeCurrency === 'USD') {
        const rehydrated = hydrateTickerPrediction(
          t,
          entry.assetType || 'US',
          'USD',
          entry.dailyCloses,
          nextFx,
          predictorConfig
        );
        nextCache[t] = { ...rehydrated, source: entry.source || 'live', dailyCloses: entry.dailyCloses };
      }
    }
  }

  if (updated > 0) {
    persistMarketCache(nextCache, nextFx);
  }

  if (updated === 0) {
    return {
      ok: false,
      updated: 0,
      failed,
      fetched: stats.fetched,
      fromCache: stats.fromCache,
      fxRateIDR: nextFx,
      marketCache: nextCache,
      message: 'Could not reach live prices — keeping cached prices',
    };
  }

  const fxNote = `FX Rp ${Math.round(nextFx).toLocaleString('id-ID')}`;
  const message = failed > 0
    ? `Updated ${updated} quote${updated === 1 ? '' : 's'} (${failed} failed) • ${fxNote}`
    : `Updated ${updated} live quote${updated === 1 ? '' : 's'} • ${fxNote}`;

  return {
    ok: true,
    updated,
    failed,
    fetched: stats.fetched,
    fromCache: stats.fromCache,
    updatedTickers: settled.filter(Boolean).map((x) => x.ticker),
    fxRateIDR: nextFx,
    marketCache: nextCache,
    message,
  };
}

/* ------------------------------------------------------------------------ */
/* 5. Backups                                                                */
/* ------------------------------------------------------------------------ */

function redactedClone(state) {
  const copy = JSON.parse(JSON.stringify(state));
  if (copy.userSettings) copy.userSettings.lastCloudSyncAt = null;
  return copy;
}

/* ------------------------------------------------------------------------ */
/* 6. Cloud account + sync (Supabase GoTrue + PostgREST, zero dependencies)  */
/* ------------------------------------------------------------------------ */

const cloud = {
  url: SUPABASE_URL,
  key: SUPABASE_PUBLISHABLE_KEY,
  held: false, // true while the account copy is being loaded: nothing may be pushed yet
  dirty: false, // changes exist that the account has not confirmed yet
  status: 'local', // 'local' | 'synced' | 'syncing' | 'error'
  message: '',
  lastSyncAt: null,
  listeners: new Set(),
  pushTimer: null,
  skipNext: false,
  pendingState: null,
};

function cloudBase() {
  const u = String(cloud.url || '').trim().replace(/\/+$/, '');
  return /^https:\/\/[^\s/]+$/i.test(u) || /^http:\/\/(localhost|127\.0\.0\.1)(:\d+)?$/i.test(u) ? u : '';
}

function cloudKey() {
  const k = String(cloud.key || '').trim();
  return k && !/PASTE|^<|>$/i.test(k) ? k : '';
}

function cloudConfigured() {
  return !!(cloudBase() && cloudKey());
}

function isOffline() {
  try {
    return typeof navigator !== 'undefined' && navigator.onLine === false;
  } catch (err) {
    return false;
  }
}

function readSession() {
  try {
    const raw = window.localStorage.getItem(SUPABASE_SESSION_KEY);
    if (!raw) return null;
    const s = JSON.parse(raw);
    if (isObj(s) && typeof s.access_token === 'string' && s.access_token && isObj(s.user) && s.user.id) return s;
  } catch (err) { /* unreadable session = signed out */ }
  return null;
}

function writeSession(s) {
  try { window.localStorage.setItem(SUPABASE_SESSION_KEY, JSON.stringify(s)); return true; } catch (err) { return false; }
}

function clearSession() {
  try { window.localStorage.removeItem(SUPABASE_SESSION_KEY); } catch (err) { /* ignore */ }
}

function cloudStatusSnapshot() {
  const session = readSession();
  return {
    status: cloud.status,
    message: cloud.message,
    lastSyncAt: cloud.lastSyncAt,
    configured: cloudConfigured(),
    dirty: cloud.dirty,
    signedIn: !!session,
    email: session ? session.user.email || '' : '',
  };
}

function cloudEmit(status, message = '') {
  cloud.status = status;
  cloud.message = message;
  const snap = cloudStatusSnapshot();
  cloud.listeners.forEach((fn) => { try { fn(snap); } catch (err) { /* listener bugs must not break sync */ } });
}

function cloudHeaders({ token, authless, extra } = {}) {
  const key = cloudKey();
  const h = { apikey: key, 'Content-Type': 'application/json' };
  // Publishable keys are not JWTs: the auth endpoints take apikey only.
  if (!(authless && /^sb_publishable_/.test(key))) h.Authorization = `Bearer ${token || key}`;
  return { ...h, ...(extra || {}) };
}

/**
 * Error text for /rest/v1/* failures that keeps Supabase's own message and code, so it is
 * clear whether the problem is the token, the table, or Row Level Security.
 */
function restErrorText(status, data) {
  const msg = isObj(data) ? String(data.message || data.msg || data.error_description || data.error || '') : '';
  const code = isObj(data) ? String(data.code || data.error_code || '') : '';
  const hint = isObj(data) && data.hint ? ` Hint: ${data.hint}` : '';
  const low = `${msg} ${code}`.toLowerCase();
  let kind;
  if (status === 401 || /jwt|token|pgrst30[0-9]|invalid api key|apikey/.test(low)) kind = 'Sign-in token problem';
  else if (/row-level security|rls|42501/.test(low) || status === 403) kind = 'Permission (RLS) problem';
  else if (/42p01|pgrst205|pgrst200|does not exist|could not find the table|relation/.test(low) || status === 404) kind = 'Table problem (myuang_user_data missing?)';
  else if (status >= 500) kind = 'Server problem';
  else kind = 'Request problem';
  const detail = [status ? `HTTP ${status}` : '', code, msg].filter(Boolean).join(' · ');
  return `${kind}: ${detail || 'no details returned'}.${hint}`;
}

/** Plain-language message for an auth/network failure. */
function friendlyError(status, data, network, kind) {
  const raw = isObj(data) ? String(data.msg || data.error_description || data.message || data.error || '') : '';
  const code = isObj(data) ? String(data.error_code || data.code || '') : '';
  const low = `${raw} ${code}`.toLowerCase();
  if (kind === 'rest' && !network) return restErrorText(status, data);
  if (network) {
    return isOffline() ? "You're offline. Check your internet connection and try again." : "Can't reach the server. Check your internet connection (or any blocker/firewall) and try again.";
  }
  if (/invalid login|invalid_credentials|invalid grant/.test(low)) return 'Incorrect email or password.';
  if (/already registered|already been registered|user_already_exists|email_exists/.test(low)) return 'That email is already registered. Try Sign In instead.';
  if (/not confirmed|email_not_confirmed/.test(low)) return 'Please confirm your email first. Check your inbox for the confirmation link.';
  if (/weak_password|password should|at least \d+ char/.test(low)) return raw || 'That password is too weak. Try a longer one.';
  if (/valid email|email_address_invalid|invalid.*email/.test(low)) return 'Please enter a valid email address.';
  if (status === 429 || /rate limit|over_request_rate|too many/.test(low)) return 'Too many attempts. Please wait a minute and try again.';
  if (status === 401 || status === 403) return kind === 'rest' ? 'Your session expired. Please sign in again.' : 'Sign-in was refused. Please try again.';
  if (status === 404) return kind === 'rest' ? "Your account storage isn't set up yet. Please contact support." : 'Service not found. Please try again later.';
  if (status >= 500) return 'The service is having trouble right now. Please try again in a moment.';
  return raw || (status ? `Something went wrong (${status}). Please try again.` : 'Something went wrong. Please try again.');
}

/** One fetch with timeout; never throws. @returns {{ok:boolean,status:number,data:any,error:string,network:boolean}} */
async function cloudFetch(path, { method = 'GET', body, token, authless, extra, kind = 'auth' } = {}) {
  const base = cloudBase();
  if (!base || !cloudKey()) return { ok: false, status: 0, data: null, error: 'Account service is not available', network: false };
  if (typeof fetch !== 'function') return { ok: false, status: 0, data: null, error: friendlyError(0, null, true, kind), network: true };
  const ctrl = typeof AbortController !== 'undefined' ? new AbortController() : null;
  const timer = ctrl ? setTimeout(() => ctrl.abort(), SYNC_TIMEOUT_MS) : null;
  try {
    const res = await fetch(`${base}${path}`, {
      method,
      signal: ctrl ? ctrl.signal : undefined,
      headers: cloudHeaders({ token, authless, extra }),
      body: body === undefined ? undefined : JSON.stringify(body),
    });
    let data = null;
    try { data = await res.json(); } catch (err) { data = null; }
    return { ok: !!res.ok, status: res.status, data, error: res.ok ? '' : friendlyError(res.status, data, false, kind), network: false };
  } catch (err) {
    return { ok: false, status: 0, data: null, error: friendlyError(0, null, true, kind), network: true };
  } finally {
    if (timer) clearTimeout(timer);
  }
}

/**
 * Reads a session from a GoTrue response. Handles both shapes Supabase uses:
 * top-level ({ access_token, refresh_token, user }) and nested ({ session: {...}, user }).
 * Returns null when there is no access token (e.g. signup awaiting email confirmation).
 */
function sessionFromAuth(data) {
  if (!isObj(data)) return null;
  const sess = isObj(data.session) ? data.session : null;
  const pick = (k) => {
    if (typeof data[k] === 'string' && data[k]) return data[k];
    if (sess && typeof sess[k] === 'string' && sess[k]) return sess[k];
    return '';
  };
  const accessToken = pick('access_token');
  if (!accessToken) return null;
  const user = (sess && isObj(sess.user) ? sess.user : null) || (isObj(data.user) ? data.user : null);
  if (!user || !user.id) return null;
  return {
    access_token: accessToken,
    refresh_token: pick('refresh_token'),
    user: { id: String(user.id), email: String(user.email || '') },
  };
}

function validCredentials(email, password) {
  const e = String(email || '').trim();
  const p = String(password || '');
  if (!/^[^\s@]+@[^\s@]+\.[^\s@]+$/.test(e)) return { error: 'Please enter a valid email address.' };
  if (p.length < 6) return { error: 'Your password needs at least 6 characters.' };
  return { email: e, password: p };
}

async function signUpWithEmail(email, password) {
  const c = validCredentials(email, password);
  if (c.error) return { ok: false, user: null, error: c.error };
  const res = await cloudFetch('/auth/v1/signup', { method: 'POST', body: { email: c.email, password: c.password }, authless: true });
  if (!res.ok) return { ok: false, user: null, error: res.error };
  const session = sessionFromAuth(res.data);
  if (session) {
    writeSession(session);
    cloudEmit('local', '');
    return { ok: true, user: session.user, error: '', needsConfirmation: false };
  }
  // Email confirmation enabled: account exists but there is no session yet.
  const u = isObj(res.data) ? (isObj(res.data.user) ? res.data.user : res.data) : null;
  if (u && Array.isArray(u.identities) && u.identities.length === 0) {
    return { ok: false, user: null, error: 'That email is already registered. Try Sign In instead.' };
  }
  return { ok: true, user: u && u.id ? { id: String(u.id), email: String(u.email || c.email) } : null, error: '', needsConfirmation: true };
}

async function signInWithEmail(email, password) {
  const c = validCredentials(email, password);
  if (c.error) return { ok: false, user: null, error: c.error };
  const res = await cloudFetch('/auth/v1/token?grant_type=password', { method: 'POST', body: { email: c.email, password: c.password }, authless: true });
  if (!res.ok) return { ok: false, user: null, error: res.error };
  const session = sessionFromAuth(res.data);
  if (!session) return { ok: false, user: null, error: 'Unexpected response from the server. Please try again.' };
  writeSession(session);
  cloudEmit('local', '');
  return { ok: true, user: session.user, error: '' };
}

async function refreshSession() {
  const s = readSession();
  if (!s || !s.refresh_token) return null;
  const res = await cloudFetch('/auth/v1/token?grant_type=refresh_token', { method: 'POST', body: { refresh_token: s.refresh_token }, authless: true });
  if (!res.ok) {
    // A rejected refresh token means the session is dead; a network failure keeps it for later.
    if (!res.network && (res.status === 400 || res.status === 401 || res.status === 403)) { clearSession(); cloudEmit('local', 'Session expired. Please sign in again.'); }
    return null;
  }
  const next = sessionFromAuth(res.data);
  if (!next) return null;
  writeSession(next);
  return next;
}

/** Authenticated PostgREST call (Bearer = the user's access token) with one transparent token refresh. */
async function cloudRest(path, opts = {}) {
  let session = readSession();
  if (!session) return { ok: false, status: 401, data: null, error: 'Not signed in', network: false };
  let res = await cloudFetch(path, { ...opts, kind: 'rest', token: session.access_token });
  if (!res.ok && res.status === 401) {
    session = await refreshSession();
    if (!session) return { ...res, error: `${res.error} Your session could not be refreshed; please sign in again.` };
    res = await cloudFetch(path, { ...opts, kind: 'rest', token: session.access_token });
  }
  return res;
}

async function signOutCloud() {
  const session = readSession();
  clearTimeout(cloud.pushTimer);
  cloud.pushTimer = null;
  cloud.pendingState = null;
  cloud.lastSyncAt = null;
  cloud.dirty = false;
  cloud.held = false;
  clearSession();
  cloudEmit('local', '');
  if (session && !isOffline()) {
    await cloudFetch('/auth/v1/logout', { method: 'POST', token: session.access_token }); // best effort
  }
  return { ok: true };
}

/** Upsert this user's single row. Never throws. */
async function pushCloudState(stateSnapshot) {
  const session = readSession();
  if (!session) return { ok: false, skipped: true, error: 'Not signed in' };
  if (isOffline()) { cloud.dirty = true; cloudEmit('local', 'Offline'); return { ok: false, offline: true, error: friendlyError(0, null, true, 'rest') }; }
  let payload;
  try { payload = redactedClone(stateSnapshot); } catch (err) { return { ok: false, error: 'Could not prepare your data for saving' }; }
  cloudEmit('syncing', '');
  const updatedAt = new Date().toISOString();
  const res = await cloudRest(`/rest/v1/${CLOUD_TABLE}?on_conflict=user_id`, {
    method: 'POST',
    body: { user_id: session.user.id, payload, updated_at: updatedAt },
    extra: { Prefer: 'resolution=merge-duplicates,return=representation' },
  });
  if (!res.ok) {
    cloud.dirty = true;
    if (res.network && isOffline()) cloudEmit('local', 'Offline');
    else cloudEmit('error', res.error);
    return { ok: false, offline: res.network && isOffline(), error: res.error };
  }
  const row = Array.isArray(res.data) ? res.data[0] : null;
  const stamp = row && typeof row.updated_at === 'string' ? row.updated_at : updatedAt;
  cloud.lastSyncAt = stamp;
  cloud.dirty = !!cloud.pushTimer; // a newer edit may already be queued
  cloudEmit('synced', '');
  return { ok: true, updated_at: stamp, error: '' };
}

/** Fetch this user's row. payload is null when no row exists yet. */
async function pullCloudState() {
  const session = readSession();
  if (!session) return { ok: false, payload: null, updated_at: null, error: 'Not signed in' };
  if (isOffline()) return { ok: false, payload: null, updated_at: null, error: friendlyError(0, null, true, 'rest') };
  cloudEmit('syncing', '');
  const res = await cloudRest(`/rest/v1/${CLOUD_TABLE}?user_id=eq.${encodeURIComponent(session.user.id)}&select=payload,updated_at`);
  if (!res.ok) {
    if (res.network && isOffline()) cloudEmit('local', 'Offline');
    else cloudEmit('error', res.error);
    return { ok: false, payload: null, updated_at: null, error: res.error };
  }
  const row = Array.isArray(res.data) && res.data.length ? res.data[0] : null;
  cloudEmit(cloud.lastSyncAt ? 'synced' : 'local', '');
  if (!row || !isObj(row.payload)) return { ok: true, payload: null, updated_at: null, error: '' };
  return { ok: true, payload: row.payload, updated_at: row.updated_at || null, error: '' };
}

function scheduleCloudAutoPush(state) {
  if (!readSession()) return;
  if (cloud.held) { cloud.pendingState = null; return; }
  if (cloud.skipNext) { cloud.skipNext = false; return; }
  cloud.pendingState = state;
  cloud.dirty = true;
  clearTimeout(cloud.pushTimer);
  if (isOffline()) { cloud.pushTimer = null; cloudEmit('local', 'Offline'); return; }
  cloud.pushTimer = setTimeout(() => {
    cloud.pushTimer = null;
    const snap = cloud.pendingState;
    cloud.pendingState = null;
    if (snap) pushCloudState(snap); // status pill reflects failures; dirty stays true until it succeeds
  }, CLOUD_PUSH_DEBOUNCE_MS);
}

/**
 * Builds the next state from a cloud payload while keeping this device's own
 * display prefs and internal settings.
 */
export function hydrateFromCloudPayload(localState, payload, updatedAt) {
  const next = normalizeState(payload);
  const lu = (localState && localState.userSettings) || {};
  const nu = next.userSettings;
  for (const k of PREF_FIELDS) {
    if (lu[k] !== undefined) nu[k] = lu[k];
  }
  if (typeof lu.marketProxyUrl === 'string') nu.marketProxyUrl = lu.marketProxyUrl;
  nu.lastCloudSyncAt = updatedAt && Number.isFinite(Date.parse(updatedAt)) ? updatedAt : null;
  return next;
}

export const SupabaseSync = {
  isConfigured: cloudConfigured,
  getSession() {
    const s = readSession();
    return s ? { userId: s.user.id, email: s.user.email || '' } : null;
  },
  getStatus: cloudStatusSnapshot,
  onStatus(fn) {
    cloud.listeners.add(fn);
    return () => cloud.listeners.delete(fn);
  },
  /** True while changes exist that the account has not confirmed (queued, failed, or in flight). */
  isDirty() { return cloud.dirty; },
  /** While held, no automatic push happens (used while the account copy is loading, so defaults never overwrite it). */
  holdPush(on) {
    cloud.held = !!on;
    if (on) { clearTimeout(cloud.pushTimer); cloud.pushTimer = null; cloud.pendingState = null; }
  },
  /** Mark a pull/hydrate as a completed sync without pushing. */
  markSynced(stamp) {
    cloud.lastSyncAt = stamp || new Date().toISOString();
    cloud.dirty = false;
    cloudEmit('synced', '');
  },
  /** Drop a queued (debounced) push, e.g. when the caller pushes immediately instead. */
  cancelDebounce() {
    clearTimeout(cloud.pushTimer);
    cloud.pushTimer = null;
    cloud.pendingState = null;
  },
  /** The next persistState() will not schedule a cloud push (used right after hydrating from the cloud). */
  skipNextAutoPush() { cloud.skipNext = true; },
  signUpWithEmail,
  signInWithEmail,
  signOutCloud,
  pushCloudState,
  pullCloudState,
};

/* ------------------------------------------------------------------------ */
/* 7. Exports                                                                */
/* ------------------------------------------------------------------------ */

function triggerDownload(filename, text, mime) {
  try {
    const blob = new Blob([text], { type: mime });
    const url = URL.createObjectURL(blob);
    const a = document.createElement('a');
    a.href = url;
    a.download = filename;
    a.rel = 'noopener';
    document.body.appendChild(a);
    a.click();
    a.remove();
    setTimeout(() => URL.revokeObjectURL(url), 1500);
    return true;
  } catch (err) {
    return false;
  }
}

/**
 * Downloads a full JSON backup (sync bookkeeping is blanked out).
 * @returns {{filename:string, json:string, downloaded:boolean}}
 */
export function exportStateJSON(state) {
  const json = JSON.stringify(
    { app: 'MyUang', schemaVersion: SCHEMA_VERSION, exportedAt: new Date().toISOString(), state: redactedClone(state) },
    null,
    2
  );
  const filename = `myuang-backup-${getTodayISO()}.json`;
  return { filename, json, downloaded: triggerDownload(filename, json, 'application/json') };
}

function csvCell(value) {
  let s = value === null || value === undefined ? '' : String(value);
  if (/^[=+\-@\t\r]/.test(s)) s = `'${s}`; // spreadsheet formula-injection guard
  return `"${s.replace(/"/g, '""')}"`;
}

/**
 * Downloads the ledger as CSV (UTF-8 with BOM so Excel reads it correctly).
 * @returns {{filename:string, csv:string, downloaded:boolean}}
 */
export function exportTransactionsCSV(state) {
  const header = ['Date', 'Title', 'Type', 'Category', 'Amount_IDR', 'Value_Check'];
  const rows = (state && Array.isArray(state.transactions) ? state.transactions : [])
    .slice()
    .sort((a, b) => (a.date < b.date ? -1 : a.date > b.date ? 1 : 0))
    .map((tx) => [tx.date, tx.title, tx.type, tx.category, Math.round(Number(tx.amount) || 0), tx.valueTag || '']);
  const csv = '﻿' + [header, ...rows].map((r) => r.map(csvCell).join(',')).join('\r\n');
  const filename = `myuang-ledger-${getTodayISO()}.csv`;
  return { filename, csv, downloaded: triggerDownload(filename, csv, 'text/csv;charset=utf-8') };
}
