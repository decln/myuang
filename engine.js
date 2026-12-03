/**
 * MyUang — engine.js
 * ---------------------------------------------------------------------------
 * Pure selector engine: raw state in, derived view-models out.
 *
 *   Date helpers     getTodayISO, addDaysISO, diffDaysISO, formatShortDate,
 *                    nextPaydayISO
 *   Payday           paydayConfigFrom, isPaydayOn, nextPaydayFromConfig, projectPaydays
 *   Stress           normalizeSubStress
 *   Money I/O        parseSmartAmount, formatMoney, formatCompact, formatEditableAmount
 *   Selectors        derivePortfolio, deriveTimeline, deriveTelemetry
 *   Self-check       verifyEngineInvariants (never runs on import)
 *
 * Rules: every monetary value is a whole-integer IDR amount; USD only appears
 * inside the display formatters (via fxRateIDR). Splits / weights are basis
 * points (10000 = 100.00%). No host/browser globals, no storage, no network.
 */

import { createSeedMarketCache } from './predictor.js';

/* ------------------------------------------------------------------------ */
/* Constants & tiny helpers                                                  */
/* ------------------------------------------------------------------------ */

const DEFAULT_FX_RATE_IDR = 16000;
const SATOSHI_SCALE = 100000000;
const DAY_MS = 86400000;
const PAST_DAYS = 14;
const HABIT_SPAN_DAYS = 30;
const IMPULSE_MULTIPLIER = 3;
const AUTO_BURN_FLOOR_IDR = 25000;
const GHOST_BURN_MULTIPLIER = 1.18;
const MAX_HORIZON = 90;
const DEFAULT_PAYDAY_DOM = 25;

const clamp = (v, lo, hi) => Math.min(hi, Math.max(lo, v));
const round1 = (v) => Math.round(v * 10) / 10;
const round2 = (v) => Math.round(v * 100) / 100;

function numOr(v, fallback) {
  if (v === null || v === undefined || v === '') return fallback;
  const n = Number(v);
  return Number.isFinite(n) ? n : fallback;
}

const idr = (v) => Math.round(numOr(v, 0));
const safeFx = (fx) => (numOr(fx, 0) > 0 ? Number(fx) : DEFAULT_FX_RATE_IDR);
const STOCK_SCALE = 1000000; // stocks / ETFs: 10^6 units = 1 share (6 decimals)

/** Integer units per whole share/coin: crypto 10^8 (satoshi), everything else 10^6 (micro-shares). */
export const unitScale = (assetType) => (assetType === 'CRYPTO' ? SATOSHI_SCALE : STOCK_SCALE);
export const unitDecimals = (assetType) => (assetType === 'CRYPTO' ? 8 : 6);

/** Quantity typed by the user (shares / coins / IDX lots) -> integer units. */
export function qtyToUnits(qty, assetType, isLot = false) {
  const q = Number(qty);
  if (!Number.isFinite(q) || q <= 0) return 0;
  const mult = isLot && assetType === 'IDX' ? 100 : 1;
  return Math.round(q * mult * unitScale(assetType));
}

/** Rupiah amount at a per-unit IDR price -> integer units (6 decimals, crypto 8). */
export function amountToUnits(amountIDR, priceIDR, assetType) {
  const a = Number(amountIDR); const p = Number(priceIDR);
  if (!(a > 0) || !(p > 0)) return 0;
  return Math.round((a / p) * unitScale(assetType));
}

export const unitsToQty = (units, assetType) => units / unitScale(assetType);

function median(sorted) {
  const n = sorted.length;
  if (!n) return 0;
  const mid = n >> 1;
  return n % 2 ? sorted[mid] : (sorted[mid - 1] + sorted[mid]) / 2;
}

/* ------------------------------------------------------------------------ */
/* 1. Date helpers — local calendar, no UTC drift                            */
/* ------------------------------------------------------------------------ */

const ISO_RE = /^(\d{4})-(\d{2})-(\d{2})$/;

function parseISOParts(iso) {
  const m = ISO_RE.exec(String(iso));
  if (!m) return null;
  const y = Number(m[1]);
  const mo = Number(m[2]);
  const d = Number(m[3]);
  if (mo < 1 || mo > 12 || d < 1 || d > daysInMonth(y, mo)) return null;
  return { y, mo, d };
}

function toISO(dt) {
  const y = dt.getFullYear();
  const m = String(dt.getMonth() + 1).padStart(2, '0');
  const d = String(dt.getDate()).padStart(2, '0');
  return `${y}-${m}-${d}`;
}

/** Days in month; `month1` is 1-based. */
function daysInMonth(year, month1) {
  return new Date(year, month1, 0).getDate();
}

/** Clamp a day-of-month (e.g. 31) to the real last day of that month. */
function clampDom(year, month1, dom) {
  const d = Math.trunc(numOr(dom, 1));
  return clamp(d, 1, daysInMonth(year, month1));
}

export function getTodayISO() {
  return toISO(new Date());
}

/** Returns '' for an invalid base date. */
export function addDaysISO(baseISO, offsetDays) {
  const p = parseISOParts(baseISO);
  if (!p) return '';
  // Built from local Y-M-D components; setDate handles month/year rollover.
  const dt = new Date(p.y, p.mo - 1, p.d);
  dt.setDate(dt.getDate() + Math.trunc(numOr(offsetDays, 0)));
  return toISO(dt);
}

/** Whole calendar days from `fromISO` to `toISO` (DST-proof). NaN on bad input. */
export function diffDaysISO(fromISO, toISOStr) {
  const a = parseISOParts(fromISO);
  const b = parseISOParts(toISOStr);
  if (!a || !b) return NaN;
  return Math.round((Date.UTC(b.y, b.mo - 1, b.d) - Date.UTC(a.y, a.mo - 1, a.d)) / DAY_MS);
}

export function formatShortDate(isoStr) {
  const p = parseISOParts(isoStr);
  if (!p) return '';
  return new Date(p.y, p.mo - 1, p.d).toLocaleDateString('en-US', { month: 'short', day: 'numeric' });
}

/**
 * Next payday strictly after today (so the result is always >= 1 day away).
 * paydayDom is clamped to each month's length (31 -> Feb 28/29, Apr 30, ...).
 */
export function nextPaydayISO(todayISO, paydayDom) {
  const p = parseISOParts(todayISO);
  if (!p) return '';
  const domThis = clampDom(p.y, p.mo, paydayDom);
  if (p.d < domThis) {
    return `${p.y}-${String(p.mo).padStart(2, '0')}-${String(domThis).padStart(2, '0')}`;
  }
  const ny = p.mo === 12 ? p.y + 1 : p.y;
  const nm = p.mo === 12 ? 1 : p.mo + 1;
  const domNext = clampDom(ny, nm, paydayDom);
  return `${ny}-${String(nm).padStart(2, '0')}-${String(domNext).padStart(2, '0')}`;
}

/* ------------------------------------------------------------------------ */
/* 1b. Flexible payday schedule + subscription helpers                       */
/* ------------------------------------------------------------------------ */

const MAX_INTERVAL_DAYS = 3650;

/**
 * Resolve the payday schedule from user settings.
 *   mode 'dom'      : day of month 1-31 (clamped to the last day of shorter months)
 *   mode 'interval' : every N days counted from an anchor date (any payday in the cycle;
 *                     a missing/invalid anchor means "N days from today")
 */
export function paydayConfigFrom(us, todayISO) {
  const u = us || {};
  const mode = u.paydayMode === 'interval' ? 'interval' : 'dom';
  const dom = clamp(Math.round(numOr(u.paydayDom, DEFAULT_PAYDAY_DOM)), 1, 31);
  const interval = clamp(Math.round(numOr(u.paydayIntervalDays, 30)), 1, MAX_INTERVAL_DAYS);
  const anchor = parseISOParts(u.paydayAnchorISO) ? u.paydayAnchorISO : (todayISO || getTodayISO());
  return { mode, dom, interval, anchor };
}

/** True when `iso` is a payday under `cfg` (from paydayConfigFrom). */
export function isPaydayOn(iso, cfg) {
  const p = parseISOParts(iso);
  if (!p || !cfg) return false;
  if (cfg.mode === 'interval') {
    const d = diffDaysISO(cfg.anchor, iso);
    return Number.isFinite(d) && ((d % cfg.interval) + cfg.interval) % cfg.interval === 0;
  }
  return p.d === clampDom(p.y, p.mo, cfg.dom);
}

/** First payday strictly after `todayISO`. */
export function nextPaydayFromConfig(todayISO, cfg) {
  if (!cfg || cfg.mode !== 'interval') return nextPaydayISO(todayISO, cfg ? cfg.dom : DEFAULT_PAYDAY_DOM);
  const d = diffDaysISO(cfg.anchor, todayISO);
  if (!Number.isFinite(d)) return '';
  const k = Math.floor(d / cfg.interval) + 1;
  return addDaysISO(cfg.anchor, k * cfg.interval);
}

/** Paydays strictly after today, up to and including `horizonDays` ahead. */
export function projectPaydays(todayISO, cfg, horizonDays) {
  const out = [];
  for (let off = 1; off <= horizonDays; off++) {
    const iso = addDaysISO(todayISO, off);
    if (isPaydayOn(iso, cfg)) out.push(iso);
  }
  return out;
}

/** A recurring item still bills on `iso` unless its optional disable date has arrived. */
function subActiveOn(s, iso) {
  return !!s && !!s.active && !(parseISOParts(s.disabledFromDate) && iso >= s.disabledFromDate);
}

/**
 * Normalise the subscription stress test: percentage change (>= -100, no upper cap),
 * target ('all' or a subscription id) and an inclusive date window (end optional).
 */
export function normalizeSubStress(raw, todayISO) {
  const r = raw && typeof raw === 'object' ? raw : {};
  const pctRaw = numOr(r.pct, 0);
  const pct = clamp(Math.round(pctRaw * 100) / 100, -100, 1e7);
  const startDate = parseISOParts(r.startDate) ? r.startDate : (todayISO || getTodayISO());
  const endDate = parseISOParts(r.endDate) && r.endDate >= startDate ? r.endDate : '';
  const targetId = typeof r.targetId === 'string' && r.targetId ? r.targetId : 'all';
  return { pct, targetId, startDate, endDate };
}

function stressMultiplierFor(s, iso, stress) {
  if (!stress || !stress.pct) return 1;
  if (stress.targetId !== 'all' && stress.targetId !== s.id) return 1;
  if (iso < stress.startDate) return 1;
  if (stress.endDate && iso > stress.endDate) return 1;
  return Math.max(0, 1 + stress.pct / 100);
}

/* ------------------------------------------------------------------------ */
/* 2. Currency parsing & formatting                                          */
/* ------------------------------------------------------------------------ */

const UNIT_MULTIPLIERS = {
  '': 1,
  rb: 1e3, ribu: 1e3, k: 1e3,
  jt: 1e6, juta: 1e6, m: 1e6,
  b: 1e9, bn: 1e9, miliar: 1e9, milyar: 1e9,
};

/**
 * Resolve '.' / ',' as thousands vs decimal separators.
 *  - both present: the right-most one is the decimal mark
 *  - one kind, repeated: thousands ("12.500.000")
 *  - one kind, once: thousands if exactly 3 digits follow AND there is no
 *    unit suffix ("12.500"); otherwise decimal ("1,5jt", "16.50")
 */
function normalizeNumber(raw, hasUnit) {
  const dots = (raw.match(/\./g) || []).length;
  const commas = (raw.match(/,/g) || []).length;
  let s = raw;

  if (dots && commas) {
    const decChar = raw.lastIndexOf('.') > raw.lastIndexOf(',') ? '.' : ',';
    const thouChar = decChar === '.' ? ',' : '.';
    if ((decChar === '.' ? dots : commas) > 1) return NaN;
    s = raw.split(thouChar).join('').replace(decChar, '.');
  } else if (dots || commas) {
    const sep = dots ? '.' : ',';
    const count = dots || commas;
    if (count > 1) {
      s = raw.split(sep).join('');
    } else {
      const after = raw.slice(raw.indexOf(sep) + 1);
      s = !hasUnit && after.length === 3 ? raw.replace(sep, '') : raw.replace(sep, '.');
    }
  }
  return Number(s);
}

function parseTerm(term) {
  const m = /^(\d[\d.,]*)([a-z]*)$/.exec(term);
  if (!m) return NaN;
  const unit = m[2];
  if (!(unit in UNIT_MULTIPLIERS)) return NaN;
  const n = normalizeNumber(m[1], unit !== '');
  return Number.isFinite(n) ? n * UNIT_MULTIPLIERS[unit] : NaN;
}

/**
 * "25rb", "25k", "1.5jt", "1,5jt", "2m", "12.500.000", "25rb + 12rb - 5k",
 * "Rp 50.000", "$12.50". No eval. A trailing operator (mid-typing) is ignored;
 * any unparseable term makes the whole expression 0.
 * @returns {number} integer IDR
 */
export function parseSmartAmount(rawStr, currency = 'IDR', fxRateIDR = DEFAULT_FX_RATE_IDR) {
  if (rawStr === null || rawStr === undefined) return 0;
  const expr = String(rawStr)
    .toLowerCase()
    .replace(/rp|idr|usd|\$/g, '')
    .replace(/\s+/g, '');
  if (!expr) return 0;

  const tokens = expr.match(/[+-]|[^+-]+/g) || [];
  let total = 0;
  let sign = 1;
  let sawTerm = false;

  for (const tok of tokens) {
    if (tok === '+') continue;
    if (tok === '-') { sign = -sign; continue; }
    const v = parseTerm(tok);
    if (!Number.isFinite(v)) return 0;
    total += sign * v;
    sign = 1;
    sawTerm = true;
  }
  if (!sawTerm) return 0;

  return currency === 'USD' ? Math.round(total * safeFx(fxRateIDR)) : Math.round(total);
}

export function formatMoney(idrInt, currency = 'IDR', mask = false, fxRateIDR = DEFAULT_FX_RATE_IDR) {
  if (mask) return currency === 'USD' ? '$ •••••' : 'Rp ••••••';
  const safeInt = idr(idrInt);
  if (currency === 'USD') {
    const usd = safeInt / safeFx(fxRateIDR);
    return new Intl.NumberFormat('en-US', {
      style: 'currency',
      currency: 'USD',
      minimumFractionDigits: Math.abs(usd) >= 100 ? 0 : 2,
      maximumFractionDigits: Math.abs(usd) >= 100 ? 0 : 2,
    }).format(usd);
  }
  const sign = safeInt < 0 ? '-' : '';
  return `${sign}Rp ${new Intl.NumberFormat('id-ID', { maximumFractionDigits: 0 }).format(Math.abs(safeInt))}`;
}

export function formatCompact(idrInt, currency = 'IDR', mask = false, fxRateIDR = DEFAULT_FX_RATE_IDR) {
  if (mask) return '•••';
  const safeInt = idr(idrInt);
  const sign = safeInt < 0 ? '-' : '';
  const abs = Math.abs(safeInt);
  const trim = (s) => s.replace(/\.0$/, '');

  if (currency === 'USD') {
    const usd = abs / safeFx(fxRateIDR);
    if (usd >= 999950) return `${sign}$${trim((usd / 1e6).toFixed(1))}M`;
    if (usd >= 999.5) return `${sign}$${trim((usd / 1000).toFixed(1))}k`;
    return `${sign}$${Math.round(usd)}`;
  }
  if (abs >= 999500) return `${sign}${trim((abs / 1e6).toFixed(1))}jt`;
  if (abs >= 1000) return `${sign}${Math.round(abs / 1000)}rb`;
  return `${sign}${abs}`;
}

/** Round-trips through parseSmartAmount. */
export function formatEditableAmount(idrInt, currency = 'IDR', fxRateIDR = DEFAULT_FX_RATE_IDR) {
  const safeInt = idr(idrInt);
  if (currency === 'USD') {
    const usd = safeInt / safeFx(fxRateIDR);
    return Number.isInteger(usd) ? String(usd) : usd.toFixed(2);
  }
  return String(safeInt);
}

/* ------------------------------------------------------------------------ */
/* 3. Portfolio                                                              */
/* ------------------------------------------------------------------------ */

/** Integer bps that sum to exactly 10000 (largest-remainder method). */
function allocateBps(values) {
  const total = values.reduce((a, v) => a + v, 0);
  if (total <= 0) return values.map(() => 0);
  const raw = values.map((v) => (v / total) * 10000);
  const out = raw.map(Math.floor);
  let rest = 10000 - out.reduce((a, v) => a + v, 0);
  const order = raw
    .map((r, i) => ({ i, frac: r - Math.floor(r) }))
    .sort((a, b) => b.frac - a.frac || a.i - b.i);
  for (let j = 0; rest > 0 && j < order.length; j++, rest--) out[order[j].i] += 1;
  return out;
}

/**
 * Average-cost portfolio ledger.
 * - Trades are applied in date order (ties keep input order).
 * - BUY cost per trade = round((units/scale) * price) + fee.
 * - SELL clamps to held units; a SELL with nothing held is ignored; the SELL
 *   fee reduces proceeds. Cost basis resets to exactly 0 when units hit 0.
 * - Holdings include fully-closed tickers (units 0) so their realized P&L
 *   stays visible; they carry 0 value and 0 allocation.
 * - includeInTimeline defaults to true when assetPrefs has no entry.
 */
export function derivePortfolio(state, marketCache) {
  const cache = marketCache || {};
  const prefs = (state && state.userSettings && state.userSettings.assetPrefs) || {};
  const trades = (state && Array.isArray(state.investmentTrades) ? state.investmentTrades : [])
    .map((t, idx) => ({ t, idx }))
    .filter(({ t }) => t && t.ticker && parseISOParts(t.date))
    .sort((a, b) => (a.t.date === b.t.date ? a.idx - b.idx : a.t.date < b.t.date ? -1 : 1))
    .map(({ t }) => t);

  const book = new Map();

  for (const tr of trades) {
    const action = String(tr.action || '').toUpperCase();
    const units = Math.round(numOr(tr.units, 0));
    const price = idr(tr.pricePerUnitIDR);
    const fee = Math.max(0, idr(tr.feeIDR));
    if (units <= 0 || price <= 0 || (action !== 'BUY' && action !== 'SELL')) continue;

    let pos = book.get(tr.ticker);
    if (!pos) {
      pos = { ticker: tr.ticker, assetType: tr.assetType, units: 0, costBasis: 0, realized: 0, lastPrice: price };
      book.set(tr.ticker, pos);
    }
    pos.assetType = tr.assetType || pos.assetType;
    pos.lastPrice = price;
    const scale = unitScale(pos.assetType);

    if (action === 'BUY') {
      pos.units += units;
      pos.costBasis += Math.round((units / scale) * price) + fee;
    } else {
      const held = pos.units;
      if (held <= 0) continue;
      const sold = Math.min(units, held);
      const avgCostPerUnit = held > 0 ? pos.costBasis / held : 0;
      const costOut = Math.round(avgCostPerUnit * sold);
      const proceeds = Math.round((sold / scale) * price) - fee;
      pos.realized += proceeds - costOut;
      pos.units = held - sold;
      pos.costBasis = pos.units === 0 ? 0 : pos.costBasis - costOut;
    }
  }

  // Tracked assets with no trades yet still get a (zero-unit) row so every card renders
  for (const a of state && Array.isArray(state.assets) ? state.assets : []) {
    if (a && a.ticker && !book.has(a.ticker)) {
      book.set(a.ticker, { ticker: a.ticker, assetType: a.assetType || 'US', units: 0, costBasis: 0, realized: 0, lastPrice: 0, tracked: true });
    }
  }

  const rows = [];
  for (const pos of book.values()) {
    const entry = cache[pos.ticker];
    const cached = entry ? numOr(entry.latestPriceIDR, 0) : 0;
    const currentPriceIDR = cached > 0 ? Math.round(cached) : pos.lastPrice;
    const scale = unitScale(pos.assetType);
    const fullUnits = pos.units / scale;
    const currentValueIDR = Math.round(fullUnits * currentPriceIDR);
    const costBasisIDR = Math.round(pos.costBasis);
    const unrealizedPnLIDR = currentValueIDR - costBasisIDR;
    const pref = prefs[pos.ticker] || {};

    rows.push({
      ticker: pos.ticker,
      assetType: pos.assetType,
      units: pos.units,
      avgBuyPriceIDR: pos.units > 0 ? Math.round(pos.costBasis / fullUnits) : 0,
      currentPriceIDR,
      costBasisIDR,
      currentValueIDR,
      unrealizedPnLIDR,
      unrealizedPnLPct: costBasisIDR > 0 ? round2((unrealizedPnLIDR / costBasisIDR) * 100) : 0,
      realizedPnLIDR: Math.round(pos.realized),
      actualAllocBps: 0,
      targetAllocBps: Math.round(numOr(pref.targetAllocBps, 0)),
      driftBps: 0,
      includeInTimeline: pref.includeInTimeline !== false,
      signal: (entry && entry.signal) || 'HOLD',
    });
  }

  const bps = allocateBps(rows.map((h) => h.currentValueIDR));
  rows.forEach((h, i) => {
    h.actualAllocBps = bps[i];
    h.driftBps = h.actualAllocBps - h.targetAllocBps;
  });
  rows.sort((a, b) => b.currentValueIDR - a.currentValueIDR || (a.ticker < b.ticker ? -1 : 1));

  const totalValueIDR = rows.reduce((a, h) => a + h.currentValueIDR, 0);
  const totalCostBasisIDR = rows.reduce((a, h) => a + h.costBasisIDR, 0);
  const totalUnrealizedPnLIDR = totalValueIDR - totalCostBasisIDR;

  return {
    holdings: rows,
    totalValueIDR,
    totalCostBasisIDR,
    totalUnrealizedPnLIDR,
    totalUnrealizedPnLPct: totalCostBasisIDR > 0 ? round2((totalUnrealizedPnLIDR / totalCostBasisIDR) * 100) : 0,
    totalRealizedPnLIDR: rows.reduce((a, h) => a + h.realizedPnLIDR, 0),
    includedValueIDR: rows.reduce((a, h) => a + (h.includeInTimeline ? h.currentValueIDR : 0), 0),
  };
}

/* ------------------------------------------------------------------------ */
/* 4. Timeline                                                               */
/* ------------------------------------------------------------------------ */

function cleanTransactions(list) {
  return (Array.isArray(list) ? list : [])
    .filter((tx) => tx && parseISOParts(tx.date) && Number.isFinite(Number(tx.amount)))
    .map((tx) => ({
      ...tx,
      amount: Math.abs(idr(tx.amount)),
      type: tx.type === 'income' ? 'income' : 'expense',
    }));
}

function dotKindFor(events, isBreach) {
  if (isBreach) return 'breach';
  if (events.some((e) => e.type === 'income')) return 'income';
  if (events.some((e) => e.type === 'wish')) return 'wish';
  if (events.some((e) => e.type === 'sub')) return 'sub';
  return 'expense';
}

/**
 * @param {object} state
 * @param {object} marketCache  ticker -> hydrateTickerPrediction() result
 * @param {{horizonDays?:number, subStress?:object, splitBps?:object,
 *          targetGoal?:object, dailyCapConfig?:object, todayISO?:string}} previewOverrides
 *        `todayISO` is an optional extra used for deterministic tests/replays.
 */
export function deriveTimeline(state, marketCache, previewOverrides = {}) {
  const ov = previewOverrides || {};
  const us = (state && state.userSettings) || {};
  const today = parseISOParts(ov.todayISO) ? ov.todayISO : getTodayISO();
  const todayParts = parseISOParts(today);

  const horizon = clamp(Math.round(numOr(ov.horizonDays, numOr(us.horizonDays, 30))), 1, MAX_HORIZON);
  const split = { needs: 5000, wants: 3000, savings: 2000, ...(us.splitBps || {}), ...(ov.splitBps || {}) };
  const capCfg = { mode: 'auto', customDailyCapIDR: 0, weeklyNoSpendTarget: 0, ...(us.dailyCapConfig || {}), ...(ov.dailyCapConfig || {}) };
  const goal = { dayOffset: 20, targetBalance: 0, ...(us.targetGoal || {}), ...(ov.targetGoal || {}) };

  const liquidBalance = idr(us.liquidBalance);
  const lockedFloor = idr(us.lockedFloor);
  const monthlyIncome = idr(us.monthlyIncome);
  const paydayCfg = paydayConfigFrom(us, today);
  const stress = normalizeSubStress(ov.subStress !== undefined ? ov.subStress : us.subStress, today);

  const txs = cleanTransactions(state && state.transactions);
  const subs = (state && Array.isArray(state.subscriptions) ? state.subscriptions : []).filter((s) => s && s.active);
  const wishes = (state && Array.isArray(state.wishlist) ? state.wishlist : []).filter((w) => w && w.enabled);
  const stressTarget = stress.targetId === 'all' ? null : subs.find((s) => s.id === stress.targetId) || null;
  const stressActive = stress.pct !== 0 && (stress.targetId === 'all' ? subs.length > 0 : !!stressTarget);
  const activeSubsMonthly = subs.reduce((a, s) => a + (subActiveOn(s, today) ? idr(s.monthlyCost) : 0), 0);

  /* ---- 4a. Past 14 days, rebuilt backwards from today's balance ---- */
  const txNetByDate = {};
  const txEventsByDate = {};
  for (const tx of txs) {
    const signed = tx.type === 'income' ? tx.amount : -tx.amount;
    txNetByDate[tx.date] = (txNetByDate[tx.date] || 0) + signed;
    (txEventsByDate[tx.date] = txEventsByDate[tx.date] || []).push({
      type: tx.type,
      label: tx.title,
      amount: signed,
      category: tx.category,
    });
  }

  const pastPoints = [];
  let running = liquidBalance; // end-of-day balance, walking back
  for (let offset = 0; offset >= -PAST_DAYS; offset--) {
    const iso = addDaysISO(today, offset);
    const net = txNetByDate[iso] || 0;
    pastPoints.unshift({
      dayOffset: offset,
      date: iso,
      balance: Math.round(running),
      netDayDelta: net,
      events: txEventsByDate[iso] || [],
    });
    running -= net;
  }

  /* ---- 4b. Dual pace + impulse shocks ---- */
  const monthKey = today.slice(0, 7);
  let monthExpense = 0;
  let recentNeedsSum = 0;
  let recentWantsSum = 0;
  let oldestAge = 0;
  const expenseByDay = {};
  for (const tx of txs) {
    const age = diffDaysISO(tx.date, today);
    if (age < 0) continue; // future-dated entries don't describe past habits
    oldestAge = Math.max(oldestAge, age);
    if (tx.type !== 'expense') continue;
    if (tx.date.slice(0, 7) === monthKey) monthExpense += tx.amount;
    if (age < HABIT_SPAN_DAYS) {
      expenseByDay[tx.date] = (expenseByDay[tx.date] || 0) + tx.amount;
      if (tx.category === 'Needs') recentNeedsSum += tx.amount;
      if (tx.category === 'Wants') recentWantsSum += tx.amount;
    }
  }
  const monthlyCalendarDailyLoss = Math.round(monthExpense / Math.max(1, todayParts.d));

  const activeDaySpends = Object.values(expenseByDay).filter((v) => v > 0).sort((a, b) => a - b);
  const medianActiveDaySpend = median(activeDaySpends);
  let shockSum = 0;
  let routineSum = 0;
  for (const v of activeDaySpends) {
    if (v > IMPULSE_MULTIPLIER * medianActiveDaySpend) shockSum += v;
    else routineSum += v;
  }
  const total30 = shockSum + routineSum;
  const impulseShockRatioPct = total30 > 0 ? round1((shockSum / total30) * 100) : 0;

  // Divide by the days actually tracked (max 30) so a new user isn't diluted.
  const observedDays = clamp(oldestAge + 1, 1, HABIT_SPAN_DAYS);
  const routineHabitBurn = routineSum / observedDays;

  let baseBurn;
  if (capCfg.mode === 'capped') baseBurn = Math.max(0, idr(capCfg.customDailyCapIDR));
  else baseBurn = activeDaySpends.length === 0 ? AUTO_BURN_FLOOR_IDR : routineHabitBurn;

  const q = clamp(numOr(capCfg.weeklyNoSpendTarget, 0), 0, 5);
  const wantsRatio = numOr(split.wants, 3000) / 10000;
  const savingsRatio = numOr(split.savings, 2000) / 10000;
  const splitMultiplier = Math.max(0.55, 1 + (wantsRatio - 0.30) * 0.9 - (savingsRatio - 0.20) * 1.1);
  const routineDailyBurn = Math.round(baseBurn * (1 - q / 7) * splitMultiplier);

  /* ---- 4c. Safe-to-Spend compass ---- */
  const daysUntilPayday = Math.max(1, diffDaysISO(today, nextPaydayFromConfig(today, paydayCfg)));
  let upcomingBeforePayday = 0;
  for (let off = 1; off < daysUntilPayday; off++) {
    const iso = addDaysISO(today, off);
    const p = parseISOParts(iso);
    for (const s of subs) {
      if (subActiveOn(s, iso) && p.d === clampDom(p.y, p.mo, s.billingDay)) {
        upcomingBeforePayday += Math.round(idr(s.monthlyCost) * stressMultiplierFor(s, iso, stress));
      }
    }
  }
  for (const w of wishes) {
    const td = numOr(w.targetDays, NaN);
    if (Number.isFinite(td) && td <= daysUntilPayday) upcomingBeforePayday += idr(w.cost);
  }
  const safeToSpendToday = Math.max(
    0,
    Math.floor((liquidBalance - lockedFloor - upcomingBeforePayday) / daysUntilPayday)
  );

  /* ---- 4d. Future cash projection ---- */
  const futurePoints = [];
  const allEventDots = [];
  let breachPoint = null;
  let cash = liquidBalance;
  let baseCash = liquidBalance; // same projection without the subscription stress test
  const baselinePoints = [];

  for (const pt of pastPoints) {
    if (pt.dayOffset < 0 && pt.events.length) {
      allEventDots.push({ ...pt, dotKind: dotKindFor(pt.events, false) });
    }
  }

  for (let offset = 0; offset <= horizon; offset++) {
    const iso = addDaysISO(today, offset);
    const p = parseISOParts(iso);
    const events = [];
    let net = 0;

    if (offset === 0) {
      events.push(...(txEventsByDate[today] || []));
      net = txNetByDate[today] || 0; // already inside liquidBalance
    } else {
      cash -= routineDailyBurn;
      baseCash -= routineDailyBurn;
      net -= routineDailyBurn;

      if (monthlyIncome > 0 && isPaydayOn(iso, paydayCfg)) {
        cash += monthlyIncome;
        baseCash += monthlyIncome;
        net += monthlyIncome;
        events.push({ type: 'income', label: 'Scheduled Payday', amount: monthlyIncome, category: 'Income' });
      }
      for (const s of subs) {
        // Disable date: occurrences on/after it never happen (history before it is untouched)
        if (subActiveOn(s, iso) && p.d === clampDom(p.y, p.mo, s.billingDay)) {
          const cBase = idr(s.monthlyCost);
          const c = Math.round(cBase * stressMultiplierFor(s, iso, stress));
          cash -= c;
          baseCash -= cBase;
          net -= c;
          events.push({ type: 'sub', label: `${s.name} (Subscription)`, amount: -c, category: 'Needs' });
        }
      }
      for (const w of wishes) {
        if (offset === Number(w.targetDays)) {
          const c = idr(w.cost);
          cash -= c;
          baseCash -= c;
          net -= c;
          events.push({ type: 'wish', label: `Planned: ${w.name}`, amount: -c, category: 'Wants' });
        }
      }
    }

    const roundedBal = Math.round(cash);
    const isFirstBreach = !breachPoint && roundedBal < lockedFloor;
    if (isFirstBreach) {
      events.push({ type: 'breach', label: 'Protected Floor Breached', amount: roundedBal - lockedFloor, category: null });
    }

    const pt = { dayOffset: offset, date: iso, balance: roundedBal, netDayDelta: net, dailyPace: -routineDailyBurn, events };
    futurePoints.push(pt);
    baselinePoints.push({ dayOffset: offset, date: iso, balance: Math.round(baseCash) });
    if (isFirstBreach) breachPoint = pt;
    if (events.length) allEventDots.push({ ...pt, dotKind: dotKindFor(events, isFirstBreach) });
  }

  /* ---- 4e. Portfolio overlay (O(1) per holding per day) ---- */
  const cache = marketCache || {};
  const portfolio = derivePortfolio(state, cache);
  const overlay = portfolio.holdings
    .filter((h) => h.includeInTimeline && h.currentValueIDR > 0)
    .map((h) => ({ value: h.currentValueIDR, proj: (cache[h.ticker] && cache[h.ticker].projection90d) || null }));

  const investedExpectedCurve = new Array(horizon + 1);
  const investedUpper1Sigma = new Array(horizon + 1);
  const investedLower1Sigma = new Array(horizon + 1);
  const totalNetWorthCurve = new Array(horizon + 1);
  for (let offset = 0; offset <= horizon; offset++) {
    let exp = 0;
    let up = 0;
    let lo = 0;
    for (const h of overlay) {
      const m = h.proj && h.proj[offset];
      exp += Math.round(h.value * (m ? m.expectedMult : 1));
      up += Math.round(h.value * (m ? m.upper1SigmaMult : 1));
      lo += Math.round(h.value * (m ? m.lower1SigmaMult : 1));
    }
    investedExpectedCurve[offset] = exp;
    investedUpper1Sigma[offset] = up;
    investedLower1Sigma[offset] = lo;
    totalNetWorthCurve[offset] = futurePoints[offset].balance + exp;
  }

  /* ---- 4e2. Stress-test overlay data: baseline curves + peak divergence ---- */
  const baselineNetWorthCurve = baselinePoints.map((b, i) => b.balance + investedExpectedCurve[i]);
  let peak = null;
  if (stressActive) {
    for (let i = 1; i <= horizon; i++) {
      const delta = futurePoints[i].balance - baselinePoints[i].balance;
      if (delta !== 0 && (!peak || Math.abs(delta) > Math.abs(peak.delta))) {
        peak = { dayOffset: i, date: futurePoints[i].date, delta, baseline: baselinePoints[i].balance, stressed: futurePoints[i].balance };
      }
    }
  }
  const stressInfo = {
    active: stressActive,
    pct: stress.pct,
    targetId: stress.targetId,
    targetLabel: stress.targetId === 'all' ? 'All Subscriptions' : (stressTarget ? stressTarget.name : ''),
    startDate: stress.startDate,
    endDate: stress.endDate,
    peak,
  };

  /* ---- 4f. Ghost baseline (prior-month pace = 1.18x routine burn) ---- */
  const ghostBurn = Math.round(routineDailyBurn * GHOST_BURN_MULTIPLIER);
  const ghostPoints = [];
  let ghost = liquidBalance;
  for (let offset = 0; offset <= horizon; offset++) {
    if (offset > 0) {
      const p = parseISOParts(futurePoints[offset].date);
      ghost -= ghostBurn;
      if (monthlyIncome > 0 && isPaydayOn(futurePoints[offset].date, paydayCfg)) ghost += monthlyIncome;
      for (const s of subs) if (subActiveOn(s, futurePoints[offset].date) && p.d === clampDom(p.y, p.mo, s.billingDay)) ghost -= idr(s.monthlyCost);
    }
    ghostPoints.push({ dayOffset: offset, date: futurePoints[offset].date, balance: Math.round(ghost) });
  }

  /* ---- 4g. Goal pin reverse-solve (against the curve the user is viewing) ---- */
  const pinDay = clamp(Math.round(numOr(goal.dayOffset, 20)), Math.min(3, horizon), horizon);
  const targetBalance = idr(goal.targetBalance);
  const projectedAtPin = us.timelineViewMode === 'networth'
    ? totalNetWorthCurve[pinDay]
    : futurePoints[pinDay].balance;
  const gapToGoal = targetBalance - projectedAtPin;
  const pin = {
    dayOffset: pinDay,
    targetBalance,
    projectedAtPin,
    gapToGoal,
    dailyTrimNeeded: gapToGoal > 0 ? Math.ceil(gapToGoal / pinDay) : 0,
  };

  return {
    today,
    horizon,
    pastPoints,
    futurePoints,
    baselinePoints: stressActive ? baselinePoints : null,
    baselineNetWorthCurve: stressActive ? baselineNetWorthCurve : null,
    stress: stressInfo,
    paydayConfig: paydayCfg,
    nextPaydayISO: nextPaydayFromConfig(today, paydayCfg),
    ghostPoints,
    investedExpectedCurve,
    investedUpper1Sigma,
    investedLower1Sigma,
    totalNetWorthCurve,
    routineDailyBurn,
    monthlyCalendarDailyLoss,
    impulseShockRatioPct,
    safeToSpendToday,
    daysUntilPayday,
    activeSubsMonthly,
    recentNeedsSum,
    recentWantsSum,
    breachPoint,
    allEventDots,
    pin,
  };
}

/* ------------------------------------------------------------------------ */
/* 5. Telemetry                                                              */
/* ------------------------------------------------------------------------ */

/**
 * dailyBurn = routine burn + subscriptions amortised per calendar day.
 * runwayDays = whole days liquidBalance lasts at dailyBurn (999 if burn is 0).
 * splitDriftPct = actual Wants share of (Needs+Wants) minus target Wants share, in %.
 */
export function deriveTelemetry(state, timeline, portfolio) {
  const us = (state && state.userSettings) || {};
  const tl = timeline || {};
  const pf = portfolio || {};

  const dailyBurn = idr(tl.routineDailyBurn) + Math.round((idr(tl.activeSubsMonthly) * 12) / 365);
  const tracked = idr(tl.recentNeedsSum) + idr(tl.recentWantsSum);
  const targetWantsPct = numOr(us.splitBps && us.splitBps.wants, 3000) / 100;
  const splitDriftPct = tracked > 0 ? round1((idr(tl.recentWantsSum) / tracked) * 100 - targetWantsPct) : 0;

  return {
    dailyBurn,
    monthlyCalendarDailyLoss: idr(tl.monthlyCalendarDailyLoss),
    impulseShockRatioPct: numOr(tl.impulseShockRatioPct, 0),
    safeToSpendToday: idr(tl.safeToSpendToday),
    habit90DayCost: dailyBurn * 90,
    splitDriftPct,
    runwayDays: dailyBurn > 0 ? Math.max(0, Math.floor(idr(us.liquidBalance) / dailyBurn)) : 999,
    portfolioValueIDR: idr(pf.totalValueIDR),
    portfolioPnLIDR: idr(pf.totalUnrealizedPnLIDR),
  };
}

/* ------------------------------------------------------------------------ */
/* 6. Self-check (call manually, e.g. from a dev console or test runner)     */
/* ------------------------------------------------------------------------ */

/** @returns {{ ok: boolean, checks: {name:string, pass:boolean, detail:string}[] }} */
export function verifyEngineInvariants() {
  const checks = [];
  const check = (name, pass, detail) => checks.push({ name, pass: !!pass, detail });
  const baseSettings = { assetPrefs: {} };

  // 1. Crypto satoshi scaling (10^8 units = 1 coin)
  {
    const price = 1512000000; // Rp per 1.0 BTC
    const pf = derivePortfolio({
      investmentTrades: [
        { id: 'c1', date: '2026-01-02', action: 'BUY', ticker: 'BTC', assetType: 'CRYPTO', units: 50000000, pricePerUnitIDR: price, feeIDR: 1000 },
      ],
      userSettings: baseSettings,
    }, { BTC: { latestPriceIDR: 1600000000, signal: 'HOLD' } });
    const h = pf.holdings[0];
    check('crypto satoshi scaling (10^8)',
      h.costBasisIDR === 756001000 && h.currentValueIDR === 800000000 && h.avgBuyPriceIDR === 1512002000,
      `cost ${h.costBasisIDR}, value ${h.currentValueIDR}, avg ${h.avgBuyPriceIDR}`);
  }

  // 2. SELL to zero resets cost basis (no NaN), oversell clamps
  {
    const pf = derivePortfolio({
      investmentTrades: [
        { id: 't1', date: '2026-01-02', action: 'BUY', ticker: 'BBCA.JK', assetType: 'IDX', units: 300000000, pricePerUnitIDR: 9000, feeIDR: 0 },
        { id: 't2', date: '2026-02-02', action: 'SELL', ticker: 'BBCA.JK', assetType: 'IDX', units: 500000000, pricePerUnitIDR: 10000, feeIDR: 0 },
        { id: 't3', date: '2026-03-02', action: 'SELL', ticker: 'BBCA.JK', assetType: 'IDX', units: 100000000, pricePerUnitIDR: 10000, feeIDR: 0 },
      ],
      userSettings: baseSettings,
    }, {});
    const h = pf.holdings[0];
    const finite = Object.values(h).every((v) => typeof v !== 'number' || Number.isFinite(v));
    check('zero-unit SELL resets cost basis',
      h.units === 0 && h.costBasisIDR === 0 && h.realizedPnLIDR === 300000 && h.avgBuyPriceIDR === 0 && finite,
      `units ${h.units}, cost ${h.costBasisIDR}, realized ${h.realizedPnLIDR}, finite ${finite}`);
  }

  // 3. paydayDom month-end rollover
  {
    const cases = [
      ['2026-01-31', 31, '2026-02-28'],
      ['2028-02-10', 31, '2028-02-29'],
      ['2026-04-15', 31, '2026-04-30'],
      ['2026-04-30', 31, '2026-05-31'],
      ['2026-12-25', 25, '2027-01-25'],
      ['2026-12-03', 25, '2026-12-25'],
    ];
    const bad = cases.filter(([t, dom, want]) => nextPaydayISO(t, dom) !== want);
    const tl = deriveTimeline({
      transactions: [], wishlist: [], subscriptions: [], investmentTrades: [],
      userSettings: { liquidBalance: 1000000, lockedFloor: 0, monthlyIncome: 500000, paydayDom: 31, horizonDays: 60 },
    }, {}, { todayISO: '2026-02-20' });
    const incomeDays = tl.futurePoints.filter((p) => p.events.some((e) => e.type === 'income')).map((p) => p.date);
    check('paydayDom month-end rollover',
      bad.length === 0 && tl.daysUntilPayday === 8 && incomeDays[0] === '2026-02-28' && incomeDays[1] === '2026-03-31',
      bad.length ? `failed: ${JSON.stringify(bad)}` : `daysUntilPayday ${tl.daysUntilPayday}, paydays ${incomeDays.join(', ')}`);
  }

  // 4. projection90d has 91 points (dayOffset 0..90)
  {
    const cache = createSeedMarketCache(DEFAULT_FX_RATE_IDR, '2026-12-03');
    const lens = Object.values(cache).map((c) => c.projection90d.length);
    const ordered = Object.values(cache).every((c) => c.projection90d.every((p, i) => p.dayOffset === i));
    check('projection90d length 91', lens.every((l) => l === 91) && ordered, `lengths ${lens.join(', ')}`);
  }

  // 5. Shorthand parser
  {
    const cases = [
      ['25rb', 25000], ['25k', 25000], ['1.5jt', 1500000], ['1,5jt', 1500000], ['2m', 2000000],
      ['12.500.000', 12500000], ['25rb + 12rb', 37000], ['50rb - 12.500', 37500], ['Rp 50.000', 50000],
    ];
    const bad = cases.filter(([s, want]) => parseSmartAmount(s) !== want);
    const usd = parseSmartAmount('12.50', 'USD', 16000);
    check('parseSmartAmount shorthand', bad.length === 0 && usd === 200000,
      bad.length ? `failed: ${JSON.stringify(bad.map(([s]) => [s, parseSmartAmount(s)]))}` : `all ok, $12.50 -> ${usd}`);
  }

  return { ok: checks.every((c) => c.pass), checks };
}
