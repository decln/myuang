/**
 * MyUang — predictor.js
 * ---------------------------------------------------------------------------
 * Pure, dependency-free price model for the portfolio overlay.
 *
 *   hydrateTickerPrediction(...)  -> one ticker's signal, diagnostics,
 *                                    30d walk-forward backtest, 91-point cone
 *   createSeedMarketCache(fx)     -> deterministic offline cache (BBCA.JK, NVDA, BTC)
 *
 * Model: Damped Holt's linear trend on log-prices, EMA7/EMA21 confirmation,
 * and a volatility-regime gate (sigma20 vs sigma250). All prices returned
 * as whole-integer IDR. No host/browser globals, no I/O, no randomness
 * (the seed generator uses a fixed-seed PRNG).
 */

/* ------------------------------------------------------------------------ */
/* Constants                                                                 */
/* ------------------------------------------------------------------------ */

const DEFAULT_FX_RATE_IDR = 16000;
const SIGMA_FALLBACK = 0.015;       // daily log-return sigma when < 20 returns
const SIGMA_SPAN = 20;
const SIGMA_LONG_SPAN = 250;
const MIN_POINTS_TO_CLASSIFY = 14;  // fewer valid closes => forced 'HOLD'
const PROJECTION_DAYS = 90;
const BACKTEST_HORIZON = 30;
const BACKTEST_MIN_ANCHOR = 15;
const EPS = 1e-12;                  // float-noise guard for flat series

/* ------------------------------------------------------------------------ */
/* Small numeric helpers                                                     */
/* ------------------------------------------------------------------------ */

const clamp = (v, lo, hi) => Math.min(hi, Math.max(lo, v));
const round1 = (v) => Math.round(v * 10) / 10;
const round2 = (v) => Math.round(v * 100) / 100;

/** Number(v) if finite, else fallback (mirrors `??` but also rejects NaN/strings). */
function numOr(v, fallback) {
  if (v === null || v === undefined || v === '') return fallback;
  const n = Number(v);
  return Number.isFinite(n) ? n : fallback;
}

/** Sample (n-1) standard deviation; null when n < 2. */
function sampleStd(arr) {
  const n = arr.length;
  if (n < 2) return null;
  let mean = 0;
  for (let i = 0; i < n; i++) mean += arr[i];
  mean /= n;
  let ss = 0;
  for (let i = 0; i < n; i++) {
    const d = arr[i] - mean;
    ss += d * d;
  }
  return Math.sqrt(ss / (n - 1));
}

/** EMA seeded with the first value (works for any length >= 1). */
function ema(values, period) {
  if (!values.length) return 0;
  const k = 2 / (period + 1);
  let e = values[0];
  for (let i = 1; i < values.length; i++) e = values[i] * k + e * (1 - k);
  return e;
}

/** Cumulative damped-trend log drift after h steps. */
function dampedDrift(effectiveT, phi, h) {
  if (h <= 0 || effectiveT === 0) return 0;
  return effectiveT * (phi * (1 - Math.pow(phi, h))) / (1 - phi);
}

function resolveParams(predictorConfig) {
  const cfg = predictorConfig || {};
  const alpha = clamp(numOr(cfg.responsiveness, 0.18), 0.10, 0.30);
  return {
    alpha,
    beta: 0.22 * alpha,
    phi: clamp(numOr(cfg.horizonBias, 0.90), 0.82, 0.96),
    k: clamp(numOr(cfg.turbulenceFilter, 1.75), 1.35, 2.10),
  };
}

/* ------------------------------------------------------------------------ */
/* Core model fit (shared by live prediction and backtest)                   */
/* ------------------------------------------------------------------------ */

/**
 * @param {number[]} pricesIDR  positive integer IDR closes, oldest -> newest (length >= 1)
 * @param {{alpha:number,beta:number,phi:number,k:number}} p
 */
function fitModel(pricesIDR, p) {
  const n = pricesIDR.length;
  const y = pricesIDR.map((v) => Math.log(v));

  const returns = [];
  for (let t = 1; t < n; t++) returns.push(y[t] - y[t - 1]);

  // Damped Holt's linear trend on log-prices
  let L = y[0];
  const initSpan = Math.min(13, n - 1);
  let T = initSpan > 0 ? (y[initSpan] - y[0]) / initSpan : 0;
  for (let t = 1; t < n; t++) {
    const prevL = L;
    L = p.alpha * y[t] + (1 - p.alpha) * (L + p.phi * T);
    T = p.beta * (L - prevL) + (1 - p.beta) * p.phi * T;
  }
  if (Math.abs(T) < EPS) T = 0; // flat series: kill float residue

  const ema7 = ema(pricesIDR, 7);
  const ema21 = ema(pricesIDR, 21);

  const sigma20 = returns.length >= SIGMA_SPAN
    ? sampleStd(returns.slice(-SIGMA_SPAN))
    : SIGMA_FALLBACK;
  const sigma250 = returns.length >= SIGMA_SPAN
    ? sampleStd(returns.slice(-SIGMA_LONG_SPAN))
    : sigma20;

  // EMA comparison with relative tolerance so a flat series reads as "equal"
  const emaGap = ema21 > 0 ? ema7 / ema21 - 1 : 0;
  const emaUp = emaGap > EPS;
  const emaDown = emaGap < -EPS;
  const calm = sigma20 <= p.k * sigma250 + EPS;

  let signal = 'HOLD';
  if (n >= MIN_POINTS_TO_CLASSIFY) {
    if (T > 0 && emaUp && calm) signal = 'UPTREND';
    else if (T < 0 && emaDown && calm) signal = 'DOWNTREND';
  }
  const effectiveT = signal === 'HOLD' ? 0 : T;

  return { T, effectiveT, signal, ema7, ema21, sigma20, sigma250 };
}

function buildProjection(effectiveT, phi, sigma20) {
  const out = new Array(PROJECTION_DAYS + 1);
  out[0] = { dayOffset: 0, expectedMult: 1, upper1SigmaMult: 1, lower1SigmaMult: 1 };
  for (let h = 1; h <= PROJECTION_DAYS; h++) {
    const logDrift = dampedDrift(effectiveT, phi, h);
    const cone = sigma20 * Math.sqrt(h);
    out[h] = {
      dayOffset: h,
      expectedMult: Math.exp(logDrift),
      upper1SigmaMult: Math.exp(logDrift + cone),
      lower1SigmaMult: Math.exp(logDrift - cone),
    };
  }
  return out;
}

/**
 * 30-day walk-forward backtest.
 * Anchor `a` = number of closes visible at forecast time (fit on prices[0..a-1]);
 * the forecast is scored against prices[a - 1 + 30]. Valid when a >= 15 and
 * a <= N - 30, so all three anchors [N-90, N-60, N-30] score on a full series.
 * Direction: UPTREND/DOWNTREND hit when the realised move has the same sign;
 * HOLD (flat forecast) hits when the realised log move stays inside the
 * +/-1 sigma cone.
 */
function runBacktest(pricesIDR, p) {
  const n = pricesIDR.length;
  const anchors = [n - 90, n - 60, n - 30];
  let hits = 0;
  let apeSum = 0;
  let used = 0;

  for (const a of anchors) {
    if (a < BACKTEST_MIN_ANCHOR || a > n - BACKTEST_HORIZON) continue;
    const fit = fitModel(pricesIDR.slice(0, a), p);
    const base = pricesIDR[a - 1];
    const actual = pricesIDR[a - 1 + BACKTEST_HORIZON];
    const predicted = base * Math.exp(dampedDrift(fit.effectiveT, p.phi, BACKTEST_HORIZON));

    const predDir = Math.sign(fit.effectiveT);
    let hit;
    if (predDir === 0) {
      hit = Math.abs(Math.log(actual / base)) <= fit.sigma20 * Math.sqrt(BACKTEST_HORIZON);
    } else {
      hit = Math.sign(actual - base) === predDir;
    }
    if (hit) hits++;
    apeSum += Math.abs(predicted - actual) / actual;
    used++;
  }

  if (used === 0) return { hitRatePct: null, mapePct: null };
  return {
    hitRatePct: Math.round((hits / used) * 100),
    mapePct: round1((apeSum / used) * 100),
  };
}

/* ------------------------------------------------------------------------ */
/* Public API                                                                */
/* ------------------------------------------------------------------------ */

/**
 * @param {string} ticker
 * @param {'IDX'|'US'|'CRYPTO'} assetType
 * @param {'IDR'|'USD'} nativeCurrency
 * @param {{date:string, close:number}[]} dailyCloses  oldest -> newest
 * @param {number} fxRateIDR
 * @param {{responsiveness?:number, horizonBias?:number, turbulenceFilter?:number}} predictorConfig
 *
 * Edge cases:
 *  - 0 valid closes: latestPriceIDR 0, lastUpdatedDate null, HOLD, flat
 *    projection with the fallback sigma cone, backtest nulls.
 *  - < 14 valid closes: signal forced to 'HOLD' (not enough history to classify).
 *  - < 20 log-returns: sigma20 = 0.015, sigma250 = sigma20.
 *  - Flat prices: T = 0, sigma = 0 -> HOLD with a zero-width cone, volRatio 1.
 *  - No scorable backtest anchor: { hitRatePct: null, mapePct: null }.
 */
export function hydrateTickerPrediction(
  ticker,
  assetType,
  nativeCurrency,
  dailyCloses,
  fxRateIDR,
  predictorConfig
) {
  const fx = numOr(fxRateIDR, DEFAULT_FX_RATE_IDR) > 0 ? numOr(fxRateIDR, DEFAULT_FX_RATE_IDR) : DEFAULT_FX_RATE_IDR;
  const ccy = String(nativeCurrency || 'IDR').toUpperCase() === 'USD' ? 'USD' : 'IDR';
  const p = resolveParams(predictorConfig);

  const rows = (Array.isArray(dailyCloses) ? dailyCloses : [])
    .map((row, idx) => {
      const close = Number(row && row.close);
      const priceIDR = Math.round(ccy === 'USD' ? close * fx : close);
      return { idx, date: row && typeof row.date === 'string' ? row.date : null, priceIDR };
    })
    .filter((r) => Number.isFinite(r.priceIDR) && r.priceIDR > 0);

  // Defensive: honour chronological order even if the caller didn't.
  rows.sort((a, b) => {
    if (a.date && b.date && a.date !== b.date) return a.date < b.date ? -1 : 1;
    return a.idx - b.idx;
  });

  const periodsPerYear = assetType === 'CRYPTO' ? 365 : 252;

  if (rows.length === 0) {
    return {
      ticker,
      assetType,
      nativeCurrency: ccy,
      lastUpdatedDate: null,
      latestPriceIDR: 0,
      signal: 'HOLD',
      diagnostics: { holtAnnualizedPct: 0, ema7vs21Pct: 0, volRatio: 1 },
      backtest30d: { hitRatePct: null, mapePct: null },
      projection90d: buildProjection(0, p.phi, SIGMA_FALLBACK),
    };
  }

  const prices = rows.map((r) => r.priceIDR);
  const fit = fitModel(prices, p);

  // Annualising a trend fitted on < 14 closes produces absurd figures; report 0.
  const annual = prices.length >= MIN_POINTS_TO_CLASSIFY
    ? (Math.exp(fit.T * periodsPerYear) - 1) * 100
    : 0;
  const diagnostics = {
    holtAnnualizedPct: Number.isFinite(annual) ? round1(annual) : 0,
    ema7vs21Pct: fit.ema21 > 0 ? round2((fit.ema7 / fit.ema21 - 1) * 100) : 0,
    volRatio: fit.sigma250 > 0 ? round2(fit.sigma20 / fit.sigma250) : 1,
  };

  return {
    ticker,
    assetType,
    nativeCurrency: ccy,
    lastUpdatedDate: rows[rows.length - 1].date,
    latestPriceIDR: prices[prices.length - 1],
    signal: fit.signal,
    diagnostics,
    backtest30d: runBacktest(prices, p),
    projection90d: buildProjection(fit.effectiveT, p.phi, fit.sigma20),
  };
}

/* ------------------------------------------------------------------------ */
/* Deterministic offline seed                                                */
/* ------------------------------------------------------------------------ */

/** mulberry32: tiny deterministic 32-bit PRNG. */
function mulberry32(seed) {
  let a = seed >>> 0;
  return function next() {
    a = (a + 0x6d2b79f5) >>> 0;
    let t = a;
    t = Math.imul(t ^ (t >>> 15), t | 1);
    t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
}

/** Standard normal via Box-Muller from a uniform source. */
function gaussian(rand) {
  let u = 0;
  while (u === 0) u = rand();
  const v = rand();
  return Math.sqrt(-2 * Math.log(u)) * Math.cos(2 * Math.PI * v);
}

function localTodayISO() {
  const d = new Date();
  return toISODate(d);
}

function toISODate(d) {
  return `${d.getFullYear()}-${String(d.getMonth() + 1).padStart(2, '0')}-${String(d.getDate()).padStart(2, '0')}`;
}

function parseISODate(iso) {
  const m = /^(\d{4})-(\d{2})-(\d{2})$/.exec(String(iso));
  return m ? new Date(Number(m[1]), Number(m[2]) - 1, Number(m[3])) : null;
}

/** N calendar dates ending at asOf (inclusive); weekdays only for exchange-traded assets. */
function buildDates(asOfISO, n, weekdaysOnly) {
  const cursor = parseISODate(asOfISO) || parseISODate(localTodayISO());
  const out = [];
  while (out.length < n) {
    const dow = cursor.getDay();
    if (!weekdaysOnly || (dow !== 0 && dow !== 6)) out.push(toISODate(cursor));
    cursor.setDate(cursor.getDate() - 1);
  }
  return out.reverse();
}

const SEED_SPECS = [
  {
    ticker: 'BBCA.JK',
    assetType: 'IDX',
    nativeCurrency: 'IDR',
    targetClose: 10125,       // Rp 10.125 per share (IDX tick = Rp 25)
    tick: 25,
    decimals: 0,
    weekdaysOnly: true,
    seed: 0x0bbca001,
    // [daysInSegment, dailyDrift, dailyVol]
    regimes: [[110, -0.0006, 0.011], [80, 0.0002, 0.010], [60, 0.0011, 0.009]],
  },
  {
    ticker: 'NVDA',
    assetType: 'US',
    nativeCurrency: 'USD',
    targetClose: 138,         // ~$138
    tick: 0,
    decimals: 2,
    weekdaysOnly: true,
    seed: 0x0a7d1a02,
    regimes: [[120, 0.0028, 0.027], [70, 0.0006, 0.031], [60, -0.0024, 0.024]],
  },
  {
    ticker: 'BTC',
    assetType: 'CRYPTO',
    nativeCurrency: 'USD',
    targetClose: 94500,       // ~$94,500
    tick: 0,
    decimals: 2,
    weekdaysOnly: false,
    seed: 0x0b7c0003,
    regimes: [[150, 0.0019, 0.024], [70, 0.0004, 0.022], [30, 0.0000, 0.052]],
  },
];

function synthCloses(spec, asOfISO) {
  const rand = mulberry32(spec.seed);
  const steps = [];
  for (const [len, mu, vol] of spec.regimes) {
    for (let i = 0; i < len; i++) steps.push(mu + vol * gaussian(rand));
  }
  const n = steps.length; // 250
  const logPath = new Array(n);
  logPath[0] = 0;
  for (let i = 1; i < n; i++) logPath[i] = logPath[i - 1] + steps[i];

  const anchor = logPath[n - 1];
  const dates = buildDates(asOfISO, n, spec.weekdaysOnly);
  const pow = Math.pow(10, spec.decimals);

  return logPath.map((lp, i) => {
    let close = spec.targetClose * Math.exp(lp - anchor);
    if (spec.tick > 0) close = Math.max(spec.tick, Math.round(close / spec.tick) * spec.tick);
    else close = Math.round(close * pow) / pow;
    return { date: dates[i], close };
  });
}

/**
 * Deterministic 250-point synthetic histories so MyUang works fully offline
 * on day 1. Prices are identical on every call; dates end at `asOfISO`
 * (defaults to the local calendar date). Stocks skip weekends, BTC trades daily.
 *
 * @param {number} [fxRateIDR=16000]
 * @param {string} [asOfISO]  optional 'YYYY-MM-DD' end date (for tests / replay)
 * @param {object} [predictorConfig]  optional, forwarded to hydrateTickerPrediction
 * @returns {Record<string, ReturnType<typeof hydrateTickerPrediction>>}
 */
/**
 * Computes full-series EMA7, EMA21, rolling 20-day volatility, turbulence
 * threshold (`k * sigma250`), and 90-day forecast for interactive technical charts.
 * Accepts either positive IDR numbers (`number[]`) or `{ date, close }[]` rows.
 */
export function computeTechnicalSeries(dailyClosesIDR, config) {
  const p = resolveParams(config);
  const rawList = Array.isArray(dailyClosesIDR) ? dailyClosesIDR : [];
  const rows = [];
  for (let i = 0; i < rawList.length; i++) {
    const item = rawList[i];
    if (item !== null && typeof item === 'object') {
      const c = Number(item.close);
      if (Number.isFinite(c) && c > 0) {
        rows.push({ date: typeof item.date === 'string' ? item.date : `D${i + 1}`, close: c });
      }
    } else {
      const c = Number(item);
      if (Number.isFinite(c) && c > 0) {
        rows.push({ date: `D${i + 1}`, close: c });
      }
    }
  }

  const n = rows.length;
  if (n === 0) {
    return {
      dates: [],
      indices: [],
      closesIDR: [],
      ema7: [],
      ema21: [],
      rollingVol20: [],
      volThreshold: p.k * SIGMA_FALLBACK,
      forecast90d: buildProjection(0, p.phi, SIGMA_FALLBACK),
      signal: 'HOLD',
      sigma20: SIGMA_FALLBACK,
      sigma250: SIGMA_FALLBACK,
    };
  }

  const dates = rows.map((r) => r.date);
  const closesIDR = rows.map((r) => r.close);
  const indices = rows.map((_, i) => i);

  const emaSeries = (period) => {
    const k = 2 / (period + 1);
    const out = new Array(n);
    out[0] = closesIDR[0];
    for (let i = 1; i < n; i++) out[i] = closesIDR[i] * k + out[i - 1] * (1 - k);
    return out;
  };

  const ema7 = emaSeries(7);
  const ema21 = emaSeries(21);

  const returns = new Array(Math.max(0, n - 1));
  for (let t = 1; t < n; t++) returns[t - 1] = Math.log(closesIDR[t] / closesIDR[t - 1]);

  const rollingVol20 = new Array(n);
  rollingVol20[0] = SIGMA_FALLBACK;
  for (let i = 1; i < n; i++) {
    if (i >= SIGMA_SPAN) {
      rollingVol20[i] = Math.max(1e-6, sampleStd(returns.slice(i - SIGMA_SPAN, i)));
    } else if (i >= 2) {
      rollingVol20[i] = Math.max(1e-6, sampleStd(returns.slice(0, i)));
    } else {
      rollingVol20[i] = SIGMA_FALLBACK;
    }
  }

  const fit = fitModel(closesIDR, p);
  const volThreshold = p.k * (fit.sigma250 > 0 ? fit.sigma250 : SIGMA_FALLBACK);

  return {
    dates,
    indices,
    closesIDR,
    ema7,
    ema21,
    rollingVol20,
    volThreshold,
    forecast90d: buildProjection(fit.effectiveT, p.phi, fit.sigma20),
    signal: fit.signal,
    sigma20: fit.sigma20,
    sigma250: fit.sigma250,
  };
}

/**
 * Offline stand-in for any tracked ticker that has no live history: a flat
 * 30-point series at the stored/manual price (-> HOLD signal, flat cone), so the
 * asset still renders everywhere. `source: 'manual'` marks it as not live.
 *
 * @param {number} priceNative price in the asset's native currency (IDR for IDX, USD otherwise)
 */
export function createFallbackMarketEntry(ticker, assetType, nativeCurrency, priceNative, fxRateIDR = DEFAULT_FX_RATE_IDR, predictorConfig, asOfISO) {
  const price = Number(priceNative);
  if (!(price > 0)) {
    return {
      ...hydrateTickerPrediction(ticker, assetType, nativeCurrency, [], fxRateIDR, predictorConfig),
      source: 'manual',
      dailyCloses: [],
    };
  }
  const dates = buildDates(asOfISO || localTodayISO(), 30, assetType !== 'CRYPTO');
  const dailyCloses = dates.map((date) => ({ date, close: price }));
  return {
    ...hydrateTickerPrediction(ticker, assetType, nativeCurrency, dailyCloses, fxRateIDR, predictorConfig),
    source: 'manual',
    dailyCloses,
  };
}

export function createSeedMarketCache(fxRateIDR = DEFAULT_FX_RATE_IDR, asOfISO, predictorConfig) {
  const asOf = asOfISO || localTodayISO();
  const cache = {};
  for (const spec of SEED_SPECS) {
    const dailyCloses = synthCloses(spec, asOf);
    cache[spec.ticker] = {
      ...hydrateTickerPrediction(
        spec.ticker,
        spec.assetType,
        spec.nativeCurrency,
        dailyCloses,
        fxRateIDR,
        predictorConfig
      ),
      dailyCloses,
    };
  }
  return cache;
}
