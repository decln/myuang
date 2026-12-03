/**
 * MyUang — app.js
 * ---------------------------------------------------------------------------
 * UI controller. Wires every DOM id in index.html to the pure engine
 * (engine.js), the predictor (predictor.js) and persistence (storage.js).
 *
 * Rendering model
 *   state  (persisted raw data)  ->  derived (engine selectors, recomputed)  ->  DOM
 *
 * Two-speed updates: pointer scrubbing, goal-pin dragging, the Stress Test
 * slider and the Model Workbench sliders write transient preview values and
 * repaint inside requestAnimationFrame; state is committed and persisted only
 * when the pointer is released (`change` event / pointerup).
 */

import {
  getTodayISO, addDaysISO, diffDaysISO, formatShortDate as formatShortDateEn, nextPaydayISO, paydayConfigFrom, nextPaydayFromConfig,
  parseSmartAmount, formatMoney, formatCompact, formatEditableAmount,
  derivePortfolio, deriveTimeline, deriveTelemetry,
  unitScale, unitDecimals, qtyToUnits, amountToUnits, unitsToQty,
} from './engine.js';
import { hydrateTickerPrediction, createSeedMarketCache, createFallbackMarketEntry, computeTechnicalSeries } from './predictor.js';
import {
  loadState, normalizeState, persistState,
  loadMarketCache, persistMarketCache, resolveMarketProxyUrl, normalizeAssetTicker,
  refreshMarketQuotes, SupabaseSync, hydrateFromCloudPayload, getBlankState, getDemoState, clearLegacyLocalData,
  exportStateJSON, exportTransactionsCSV,
} from './storage.js';

/* ========================================================================== */
/* Constants & tiny helpers                                                    */
/* ========================================================================== */

const CRYPTO_SET = new Set([
  'BTC', 'ETH', 'SOL', 'BNB', 'XRP', 'DOGE', 'ADA', 'AVAX',
  'DOT', 'MATIC', 'LINK', 'LTC', 'SUI', 'TON', 'USDT',
]);
const SATOSHI = 100000000;
const PAST_DAYS = 14;
const CHART_H = 230;
const PLOT = { top: 18, bottom: 196, left: 50, rightPad: 14 };
const DEFAULT_MODEL = { responsiveness: 0.18, horizonBias: 0.90, turbulenceFilter: 1.75 };
const MODEL_PRESETS = {
  conservative: { responsiveness: 0.12, horizonBias: 0.85, turbulenceFilter: 1.45 },
  balanced: { responsiveness: 0.18, horizonBias: 0.90, turbulenceFilter: 1.75 },
  momentum: { responsiveness: 0.26, horizonBias: 0.95, turbulenceFilter: 2.00 },
};
const RACE_COLORS = ['#10B981', '#38BDF8', '#F59E0B', '#6366F1', '#F43F5E', '#A855F7', '#14B8A6', '#EAB308', '#EC4899', '#84CC16', '#06B6D4', '#F97316'];

/** Popular assets for the Add Asset picker. `symbol` is what the user sees; it is normalised on add (BTC-USD -> BTC). */
const ASSET_PRESETS = [
  { group: 'IDX', market: 'IDX', symbol: 'BBCA.JK', name: 'Bank Central Asia' },
  { group: 'IDX', market: 'IDX', symbol: 'BBRI.JK', name: 'Bank Rakyat Indonesia' },
  { group: 'IDX', market: 'IDX', symbol: 'BMRI.JK', name: 'Bank Mandiri' },
  { group: 'IDX', market: 'IDX', symbol: 'TLKM.JK', name: 'Telkom Indonesia' },
  { group: 'IDX', market: 'IDX', symbol: 'ASII.JK', name: 'Astra International' },
  { group: 'IDX', market: 'IDX', symbol: 'GOTO.JK', name: 'GoTo Gojek Tokopedia' },
  { group: 'IDX', market: 'IDX', symbol: 'ICBP.JK', name: 'Indofood CBP Sukses Makmur' },
  { group: 'IDX', market: 'IDX', symbol: 'ADRO.JK', name: 'Adaro / Alamtri Resources' },
  { group: 'US', market: 'US', symbol: 'AAPL', name: 'Apple' },
  { group: 'US', market: 'US', symbol: 'NVDA', name: 'NVIDIA' },
  { group: 'US', market: 'US', symbol: 'MSFT', name: 'Microsoft' },
  { group: 'US', market: 'US', symbol: 'GOOGL', name: 'Alphabet (Google)' },
  { group: 'US', market: 'US', symbol: 'AMZN', name: 'Amazon' },
  { group: 'US', market: 'US', symbol: 'TSLA', name: 'Tesla' },
  { group: 'US', market: 'US', symbol: 'VOO', name: 'Vanguard S&P 500 ETF' },
  { group: 'US', market: 'US', symbol: 'QQQ', name: 'Invesco QQQ (Nasdaq-100) ETF' },
  { group: 'CRYPTO', market: 'CRYPTO', symbol: 'BTC-USD', name: 'Bitcoin' },
  { group: 'CRYPTO', market: 'CRYPTO', symbol: 'ETH-USD', name: 'Ethereum' },
  { group: 'CRYPTO', market: 'CRYPTO', symbol: 'SOL-USD', name: 'Solana' },
];
const ASSET_GROUP_LABEL = { IDX: 'Indonesia (IDX)', US: 'International / US stocks & ETFs', CRYPTO: 'Crypto' };
const ACTIVITY_PAGE = 25;

const $ = (id) => document.getElementById(id);
const $$ = (sel, root = document) => Array.from(root.querySelectorAll(sel));
const clamp = (v, lo, hi) => Math.min(hi, Math.max(lo, v));
const numOr = (v, f) => (v === null || v === undefined || v === '' || !Number.isFinite(Number(v)) ? f : Number(v));

function esc(s) {
  return String(s === null || s === undefined ? '' : s)
    .replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;')
    .replace(/"/g, '&quot;').replace(/'/g, '&#39;');
}

function genId(prefix) {
  return `${prefix}-${Date.now().toString(36)}${Math.random().toString(36).slice(2, 6)}`;
}

/* ========================================================================== */
/* App state                                                                   */
/* ========================================================================== */

let state = null;            // raw persisted state
let market = {};             // ticker -> hydrateTickerPrediction() result (committed)
let previewMarket = null;    // transient market while Model Workbench sliders are dragged
let derived = null;          // { tl, pf, tele }
let preview = {};            // transient overrides: { stressPct, targetGoal }
let previewCfg = null;       // transient predictorConfig
let undoSnapshot = null;
let toastTimer = 0;
let lastRenderedDay = '';

const ui = {
  removeArmed: null,
  assetQuery: '',
  tab: 'timeline',
  filter: 'All',
  activityLimit: ACTIVITY_PAGE,
  txType: 'expense',
  txDateISO: '',
  tradeSide: 'BUY',
  pinnedOff: null,
  scrubOff: null,
  editTxId: null,
  editWishId: null,
  balanceMode: 'balance',
  pendingPayday: 0,
  splitDraft: null,
  splitDirty: false,
  splitLast: 'wants',
  resetArmed: false,
  clearArmed: false,
  techTicker: '',
  techTf: 66,
  techScrubIdx: null,
  raceTf: 66,
  raceScrubIdx: null,
};

const geo = { W: 460, H: CHART_H, x0: PLOT.left, x1: 446, y0: PLOT.top, y1: PLOT.bottom, dMin: 0, dMax: 1, h: 30, dots: [] };

const us = () => state.userSettings;
const ccy = () => us().currency;
const fxr = () => us().fxRateIDR;
const money = (v) => formatMoney(v, ccy(), us().privacyMask, fxr());
const compact = (v) => formatCompact(v, ccy(), us().privacyMask, fxr());
const signedMoney = (v) => `${v > 0 ? '+' : v < 0 ? '−' : ''}${money(Math.abs(v))}`;
const signedCompact = (v) => `${v > 0 ? '+' : v < 0 ? '−' : ''}${compact(Math.abs(v))}`;
const editable = (v) => formatEditableAmount(v, ccy(), fxr());
const parseAmt = (raw) => parseSmartAmount(raw, ccy(), fxr());
const pctText = (v, d = 1) => `${v > 0 ? '+' : ''}${Number(v).toFixed(d)}%`;
const bpsText = (bps) => `${(bps / 100).toFixed(2).replace(/\.?0+$/, '')}%`;
const todayISO = () => getTodayISO();

/* ========================================================================== */
/* i18n: EN / ID                                                               */
/* ========================================================================== */
/* i18n: EN / ID                                                               */
/* ========================================================================== */
/* I18N:BEGIN (generated dictionary: HTML keys are data-i18n slugs; the other ID keys are the exact English strings used by tr()) */
const I18N = {
 "en": {
  "myuang": "MyUang",
  "sign_in": "Sign In",
  "liquid_cash": "Liquid Cash",
  "total_net_worth": "Total Net Worth",
  "liquid_balance": "Liquid Balance",
  "adjust_balance": "Adjust Balance",
  "safe_to_spend_today": "Safe-to-Spend Today",
  "until_payday": "until payday",
  "living_money_trajectory": "Living Money Trajectory",
  "scrub_the_curve_to_inspect_drag_the_pin_to_rever": "Scrub the curve to inspect • drag the pin to reverse-solve",
  "edit": "Edit ✎",
  "lab_to": "Lab →",
  "glide_across_the_curve_or_tap_a_dot_to_inspect_c": "✨ Glide across the curve or tap a dot to inspect cashflow & events",
  "date": "Date",
  "pinned_tap_to_clear": "PINNED • TAP TO CLEAR",
  "protected_floor": "PROTECTED FLOOR",
  "stress_test": "Stress Test",
  "target": "Target",
  "all_subscriptions": "All Subscriptions",
  "change_pct": "Change %",
  "start_date": "Start date",
  "end_date_optional": "End date (optional)",
  "reset_stress": "Reset stress",
  "prior_month_baseline": "👻 Prior Month Baseline",
  "expense": "Expense",
  "income": "Income",
  "today": "Today",
  "yesterday": "Yesterday",
  "2d_ago": "2d ago",
  "rb": "rb",
  "jt": "jt",
  "clear": "Clear",
  "wants": "Wants",
  "needs": "Needs",
  "plus_habit": "+ Habit",
  "7_day_no_spend_rhythm": "7-Day No-Spend Rhythm",
  "recent_activity": "Recent Activity",
  "all": "All",
  "cashflow_insights_and_burn_telemetry": "📊 Cashflow Insights & Burn Telemetry",
  "avg_daily_burn": "Avg Daily Burn",
  "90_day_habit_cost": "90-Day Habit Cost",
  "split_drift": "Split Drift",
  "emergency_runway": "Emergency Runway",
  "impulse_share": "Impulse Share",
  "calendar_daily_loss": "Calendar Daily Loss",
  "total_portfolio_value": "Total Portfolio Value",
  "q_guide": "? Guide",
  "refresh_refresh_quotes": "↻ Refresh Quotes",
  "unrealized_p_and_l": "Unrealized P&L",
  "realized_p_and_l": "Realized P&L",
  "buy": "Buy",
  "sell": "Sell",
  "also_adjust_liquid_cash_deduct_buys_add_sell_pro": "Also adjust Liquid Cash (deduct buys / add sell proceeds)",
  "add_your_first_asset_to_unlock_the_technical_ter": "Add your first asset to unlock the technical terminal, return race and forecasts.",
  "plus_add_asset": "+ Add Asset",
  "asset_technical_terminal": "Asset Technical Terminal",
  "price_ema_7_21_avg_cost_and_90d_forecast_plus_tu": "Price, EMA 7/21, Avg Cost & 90D Forecast + Turbulence Gate",
  "price": "Price",
  "vs_avg_buy": "vs Avg Buy",
  "ema_7_21": "EMA 7/21",
  "30d_forecast": "30D Forecast",
  "20d_rolling_volatility_vs_turbulence_gate": "20D Rolling Volatility vs Turbulence Gate",
  "relative_return_race": "Relative Return Race",
  "rebased_to_0_0_pct_at_start_of_window": "Rebased to 0.0% at start of window",
  "model_workbench": "Model Workbench",
  "tune_the_damped_trend_forecast_changes_re_run_ev": "Tune the damped-trend forecast. Changes re-run every ticker.",
  "reset": "Reset",
  "conservative": "Conservative",
  "balanced": "Balanced",
  "momentum": "Momentum",
  "30_day_walk_forward_track_record": "30-Day Walk-Forward Track Record",
  "past_forecasts_scored_against_what_actually_happ": "Past forecasts scored against what actually happened.",
  "hit_rate": "Hit Rate",
  "avg_error": "Avg Error",
  "multi_asset_holdings": "Multi-Asset Holdings",
  "no_holdings_yet_log_your_first_buy_above": "No holdings yet — log your first buy above.",
  "30d_plus_30d_cone": "30D + 30D Cone",
  "dca_avg_cost": "DCA Avg Cost",
  "unrealized": "Unrealized",
  "realized": "Realized",
  "weight_vs_target": "Weight vs Target",
  "target_pct": "Target %",
  "include_in_timeline": "Include in Timeline",
  "controlled_daily_spending": "Controlled Daily Spending",
  "auto_pace_from_your_last_30_days": "Auto pace from your last 30 days",
  "auto": "Auto",
  "custom_cap": "Custom Cap",
  "weekly_no_spend_quota": "Weekly No-Spend Quota",
  "directed_capital_split_studio": "Directed Capital Split Studio",
  "needs_essentials": "Needs (Essentials)",
  "wants_lifestyle": "Wants (Lifestyle)",
  "savings_and_future": "Savings & Future",
  "adapt": "Adapt",
  "auto_balance": "Auto-Balance",
  "needs_left": "Needs Left",
  "wants_left": "Wants Left",
  "savings_goal": "Savings Goal",
  "custom_dated_wishlist_simulator": "Custom-Dated Wishlist Simulator",
  "enabled_items_bend_the_timeline_on_their_date": "Enabled items bend the timeline on their date.",
  "in_days": "In days",
  "plus_add_to_timeline_simulation": "+ Add to Timeline Simulation",
  "payday": "Payday",
  "day_of_month": "Day of month",
  "every_n_days": "Every N days",
  "day_of_month_1_31": "Day of month (1–31)",
  "next_payday_anchor_date": "Next payday / anchor date",
  "monthly_income": "Monthly income",
  "recurring_bills_and_subscriptions": "Recurring Bills & Subscriptions",
  "billing_day": "Billing day",
  "bill": "Bill",
  "subscription": "Subscription",
  "disable_from_optional": "Disable from (optional)",
  "plus_add_recurring": "+ Add Recurring",
  "bills": "Bills",
  "subscriptions": "Subscriptions",
  "timeline": "Timeline",
  "invest_and_lab": "Invest & Lab",
  "plan_and_vaults": "Plan & Vaults",
  "explainer": "Explainer",
  "settings": "⚙️ Settings",
  "display": "Display",
  "theme": "Theme",
  "obsidian": "Obsidian",
  "light": "Light",
  "language": "Language",
  "currency": "Currency",
  "usd_to_idr_rate": "USD → IDR rate",
  "privacy_mask": "Privacy mask",
  "money_basics": "Money Basics",
  "hourly_wage": "Hourly wage",
  "quick_setup": "Quick setup",
  "starter_templates": "✨ Starter Templates",
  "data_and_backup": "Data & Backup",
  "export_json": "Export JSON",
  "export_csv": "Export CSV",
  "account_and_sync": "Account & Sync",
  "create_account": "Create Account",
  "signed_in_as": "Signed in as",
  "status": "Status",
  "synced": "Synced",
  "sign_out": "Sign Out",
  "danger_zone": "Danger Zone",
  "reset_to_demo_data": "Reset to Demo Data",
  "clear_all_data_start_at_rp_0": "Clear All Data (Start at Rp 0)",
  "tap_twice_to_confirm_demo_data_fills_your_accoun": "Tap twice to confirm. Demo Data fills your account with sample data; Clear All Data erases everything and starts blank at Rp 0.",
  "adjust_liquid_balance": "Adjust Liquid Balance",
  "align_your_timeline_with_your_real_wallet_qris_a": "Align your timeline with your real wallet, QRIS and bank totals without cluttering your spending log.",
  "save_changes": "Save Changes",
  "income_allocation": "Income Allocation",
  "savings": "Savings",
  "raise_protected_floor_by_the_savings_share": "Raise Protected Floor by the Savings share",
  "confirm_and_lock_allocation": "Confirm & Lock Allocation",
  "savings_goal_pin": "Savings Goal Pin",
  "set_an_exact_target_balance_and_day_to_reverse_s": "Set an exact target balance and day to reverse-solve your daily spending budget.",
  "target_balance": "Target Balance",
  "target_day_days_from_today": "Target Day (days from today)",
  "update_goal_pin": "Update Goal Pin",
  "edit_entry": "Edit Entry",
  "title": "Title",
  "amount": "Amount",
  "category": "Category",
  "delete": "Delete",
  "add_asset": "Add Asset",
  "custom_ticker": "Custom ticker",
  "market": "Market",
  "idx_jk": "IDX (.JK)",
  "us_global": "US / Global",
  "crypto": "Crypto",
  "ticker_symbol": "Ticker symbol",
  "target_weight_pct_optional": "Target weight % (optional)",
  "manual_fallback_price_optional": "Manual / fallback price (optional)",
  "initial_position_optional": "Initial position (optional)",
  "by_amount_rp": "By Amount (Rp)",
  "by_units_lots": "By Units/Lots",
  "investment_amount_rp": "Investment amount (Rp)",
  "quantity": "Quantity",
  "unit": "Unit",
  "shares": "Shares",
  "lots_1_lot_100_shares": "Lots (1 lot = 100 shares)",
  "leave_empty_to_add_the_asset_without_a_position": "Leave empty to add the asset without a position.",
  "type_a_symbol_idx_tickers_get_jk_automatically": "Type a symbol — IDX tickers get .JK automatically.",
  "edit_wishlist_item": "Edit Wishlist Item",
  "item_name": "Item Name",
  "estimated_cost": "Estimated Cost",
  "days_from_today": "Days From Today",
  "target_date": "Target Date",
  "update_item": "Update Item",
  "15_second_timeline_setup": "15-Second Timeline Setup",
  "load_a_realistic_profile_instantly_or_type_your_": "Load a realistic profile instantly or type your own starting numbers:",
  "allowance": "Allowance",
  "jakarta_idr": "Jakarta IDR",
  "variable": "Variable",
  "current_liquid_balance": "Current Liquid Balance",
  "monthly_income_2": "Monthly Income",
  "biggest_daily_habit_e_g_coffee_plus_lunch": "Biggest Daily Habit (e.g. Coffee + Lunch)",
  "generate_my_timeline": "Generate My Timeline",
  "saved": "Saved",
  "undo": "Undo",
  "skip": "Skip",
  "back": "Back",
  "next": "Next",
  "ph_25rb_plus_12rb": "25rb + 12rb",
  "ph_what_was_this_for_q": "What was this for?",
  "ph_5_lot_bbca_jk_9850_or_0_05_btc": "5 lot BBCA.JK @ 9850  or  0.05 BTC",
  "ph_fee_optional_e_g_8_5rb": "Fee (optional) e.g. 8.5rb",
  "ph_e_g_85rb_per_day": "e.g. 85rb per day",
  "ph_planned_item_e_g_anc_headphones": "Planned item (e.g. ANC Headphones)",
  "ph_e_g_1_5jt": "e.g. 1.5jt",
  "ph_e_g_9_5jt": "e.g. 9.5jt",
  "ph_name_e_g_rent": "Name (e.g. Rent)",
  "ph_monthly_cost": "Monthly cost",
  "ph_e_g_65rb": "e.g. 65rb",
  "ph_email": "Email",
  "ph_password": "Password",
  "ph_search_popular_assets": "Search popular assets…",
  "ph_e_g_bbni_or_aapl": "e.g. BBNI or AAPL",
  "ph_0": "0",
  "ph_e_g_9850": "e.g. 9850",
  "ph_e_g_50000": "e.g. 50000",
  "ph_e_g_0_5": "e.g. 0.5",
  "ti_account": "Account",
  "ti_switch_currency": "Switch currency",
  "ti_switch_language": "Switch language",
  "ti_switch_theme": "Switch theme",
  "ti_privacy_mask": "Privacy mask",
  "ti_settings": "Settings",
  "ti_tap_to_edit_protected_floor": "Tap to edit Protected Floor",
  "ti_tap_to_type_an_exact_goal_pin": "Tap to type an exact Goal Pin",
  "ti_lock_or_unlock_dragging_the_goal_pin": "Lock or unlock dragging the Goal Pin",
  "ti_open_invest_and_lab": "Open Invest & Lab",
  "ti_save_current_entry_as_a_habit_chip": "Save current entry as a habit chip",
  "ti_replay_the_invest_and_lab_guided_tour": "Replay the Invest & Lab guided tour",
  "ti_fetch_live_market_prices": "Fetch live market prices",
  "ti_remove_asset": "Remove asset",
  "ti_proportionally_rescale_the_three_buckets_to_tota": "Proportionally rescale the three buckets to total 100%"
 },
 "id": {
  "myuang": "MyUang",
  "sign_in": "Masuk",
  "liquid_cash": "Uang Tunai",
  "total_net_worth": "Total Kekayaan Bersih",
  "liquid_balance": "Saldo Tunai",
  "adjust_balance": "Ubah Saldo",
  "safe_to_spend_today": "Aman Dibelanjakan Hari Ini",
  "until_payday": "sampai gajian",
  "living_money_trajectory": "Lintasan Uang Hidup",
  "scrub_the_curve_to_inspect_drag_the_pin_to_rever": "Geser kurva untuk memeriksa • tarik pin untuk menghitung mundur",
  "edit": "Ubah ✎",
  "lab_to": "Lab →",
  "glide_across_the_curve_or_tap_a_dot_to_inspect_c": "✨ Geser di sepanjang kurva atau ketuk titik untuk melihat arus kas & kejadian",
  "date": "Tanggal",
  "pinned_tap_to_clear": "DISEMATKAN • KETUK UNTUK HAPUS",
  "protected_floor": "BATAS AMAN TERKUNCI",
  "stress_test": "Uji Tekanan",
  "target": "Target",
  "all_subscriptions": "Semua Langganan",
  "change_pct": "Perubahan %",
  "start_date": "Tanggal mulai",
  "end_date_optional": "Tanggal selesai (opsional)",
  "reset_stress": "Reset tekanan",
  "prior_month_baseline": "👻 Acuan Bulan Lalu",
  "expense": "Pengeluaran",
  "income": "Pemasukan",
  "today": "Hari ini",
  "yesterday": "Kemarin",
  "2d_ago": "2 hari lalu",
  "rb": "rb",
  "jt": "jt",
  "clear": "Hapus",
  "wants": "Keinginan",
  "needs": "Kebutuhan",
  "plus_habit": "+ Kebiasaan",
  "7_day_no_spend_rhythm": "Ritme 7 Hari Tanpa Belanja",
  "recent_activity": "Aktivitas Terbaru",
  "all": "Semua",
  "cashflow_insights_and_burn_telemetry": "📊 Wawasan Arus Kas & Telemetri Pengeluaran",
  "avg_daily_burn": "Rata-rata Pengeluaran Harian",
  "90_day_habit_cost": "Biaya Kebiasaan 90 Hari",
  "split_drift": "Selisih Pembagian",
  "emergency_runway": "Daya Tahan Darurat",
  "impulse_share": "Porsi Belanja Impulsif",
  "calendar_daily_loss": "Kerugian Harian Kalender",
  "total_portfolio_value": "Total Nilai Portofolio",
  "q_guide": "? Panduan",
  "refresh_refresh_quotes": "↻ Segarkan Harga",
  "unrealized_p_and_l": "Laba/Rugi Belum Terealisasi",
  "realized_p_and_l": "Laba/Rugi Terealisasi",
  "buy": "Beli",
  "sell": "Jual",
  "also_adjust_liquid_cash_deduct_buys_add_sell_pro": "Sesuaikan juga Uang Tunai (kurangi saat beli / tambah hasil jual)",
  "add_your_first_asset_to_unlock_the_technical_ter": "Tambahkan aset pertamamu untuk membuka terminal teknikal, adu imbal hasil, dan prakiraan.",
  "plus_add_asset": "+ Tambah Aset",
  "asset_technical_terminal": "Terminal Teknikal Aset",
  "price_ema_7_21_avg_cost_and_90d_forecast_plus_tu": "Harga, EMA 7/21, Rata-rata Beli & Prakiraan 90H + Gerbang Turbulensi",
  "price": "Harga",
  "vs_avg_buy": "vs Rata-rata Beli",
  "ema_7_21": "EMA 7/21",
  "30d_forecast": "Prakiraan 30H",
  "20d_rolling_volatility_vs_turbulence_gate": "Volatilitas Bergulir 20H vs Gerbang Turbulensi",
  "relative_return_race": "Adu Imbal Hasil Relatif",
  "rebased_to_0_0_pct_at_start_of_window": "Dinormalkan ke 0,0% di awal periode",
  "model_workbench": "Bengkel Model",
  "tune_the_damped_trend_forecast_changes_re_run_ev": "Atur prakiraan tren teredam. Perubahan dihitung ulang untuk setiap aset.",
  "reset": "Reset",
  "conservative": "Konservatif",
  "balanced": "Seimbang",
  "momentum": "Momentum",
  "30_day_walk_forward_track_record": "Rekam Jejak Walk-Forward 30 Hari",
  "past_forecasts_scored_against_what_actually_happ": "Prakiraan lampau dinilai terhadap kejadian sebenarnya.",
  "hit_rate": "Tingkat Ketepatan",
  "avg_error": "Rata-rata Galat",
  "multi_asset_holdings": "Kepemilikan Multi-Aset",
  "no_holdings_yet_log_your_first_buy_above": "Belum ada aset — catat pembelian pertamamu di atas.",
  "30d_plus_30d_cone": "Kerucut 30H + 30H",
  "dca_avg_cost": "Rata-rata Beli DCA",
  "unrealized": "belum terealisasi",
  "realized": "Terealisasi",
  "weight_vs_target": "Bobot vs Target",
  "target_pct": "Target %",
  "include_in_timeline": "Sertakan di Garis Waktu",
  "controlled_daily_spending": "Pengeluaran Harian Terkendali",
  "auto_pace_from_your_last_30_days": "Laju otomatis dari 30 hari terakhirmu",
  "auto": "Otomatis",
  "custom_cap": "Batas Kustom",
  "weekly_no_spend_quota": "Kuota Hari Tanpa Belanja Mingguan",
  "directed_capital_split_studio": "Studio Pembagian Modal Terarah",
  "needs_essentials": "Kebutuhan (Pokok)",
  "wants_lifestyle": "Keinginan (Gaya Hidup)",
  "savings_and_future": "Tabungan & Masa Depan",
  "adapt": "Sesuaikan",
  "auto_balance": "Seimbangkan Otomatis",
  "needs_left": "Sisa Kebutuhan",
  "wants_left": "Sisa Keinginan",
  "savings_goal": "Target Tabungan",
  "custom_dated_wishlist_simulator": "Simulator Daftar Keinginan Bertanggal",
  "enabled_items_bend_the_timeline_on_their_date": "Item yang aktif membelokkan garis waktu pada tanggalnya.",
  "in_days": "Dalam hari",
  "plus_add_to_timeline_simulation": "+ Tambah ke Simulasi Garis Waktu",
  "payday": "Hari Gajian",
  "day_of_month": "Tanggal tiap bulan",
  "every_n_days": "Setiap N hari",
  "day_of_month_1_31": "Tanggal tiap bulan (1–31)",
  "next_payday_anchor_date": "Gajian berikutnya / tanggal acuan",
  "monthly_income": "Pemasukan bulanan",
  "recurring_bills_and_subscriptions": "Tagihan & Langganan Rutin",
  "billing_day": "Tanggal tagihan",
  "bill": "Tagihan",
  "subscription": "Langganan",
  "disable_from_optional": "Nonaktif mulai (opsional)",
  "plus_add_recurring": "+ Tambah Rutin",
  "bills": "Tagihan",
  "subscriptions": "langganan",
  "timeline": "Garis Waktu",
  "invest_and_lab": "Investasi & Lab",
  "plan_and_vaults": "Rencana & Brankas",
  "explainer": "Penjelasan",
  "settings": "⚙️ Pengaturan",
  "display": "Tampilan",
  "theme": "Tema",
  "obsidian": "Obsidian",
  "light": "Terang",
  "language": "Bahasa",
  "currency": "Mata Uang",
  "usd_to_idr_rate": "Kurs USD → IDR",
  "privacy_mask": "Sembunyikan nominal",
  "money_basics": "Dasar Keuangan",
  "hourly_wage": "Upah per jam",
  "quick_setup": "Pengaturan cepat",
  "starter_templates": "✨ Templat Awal",
  "data_and_backup": "Data & Cadangan",
  "export_json": "Ekspor JSON",
  "export_csv": "Ekspor CSV",
  "account_and_sync": "Akun & Sinkronisasi",
  "create_account": "Buat Akun",
  "signed_in_as": "Masuk sebagai",
  "status": "Status",
  "synced": "Tersinkron",
  "sign_out": "Keluar",
  "danger_zone": "Zona Bahaya",
  "reset_to_demo_data": "Reset ke Data Demo",
  "clear_all_data_start_at_rp_0": "Hapus Semua Data (Mulai dari Rp 0)",
  "tap_twice_to_confirm_demo_data_fills_your_accoun": "Ketuk dua kali untuk konfirmasi. Data Demo mengisi akunmu dengan contoh data; Hapus Semua Data menghapus semuanya dan mulai kosong dari Rp 0.",
  "adjust_liquid_balance": "Ubah Saldo Tunai",
  "align_your_timeline_with_your_real_wallet_qris_a": "Samakan garis waktumu dengan total dompet, QRIS, dan bank aslimu tanpa memenuhi catatan pengeluaran.",
  "save_changes": "Simpan Perubahan",
  "income_allocation": "Alokasi Pemasukan",
  "savings": "Tabungan",
  "raise_protected_floor_by_the_savings_share": "Naikkan Batas Aman sebesar porsi Tabungan",
  "confirm_and_lock_allocation": "Konfirmasi & Kunci Alokasi",
  "savings_goal_pin": "Pin Target Tabungan",
  "set_an_exact_target_balance_and_day_to_reverse_s": "Tentukan saldo target dan hari yang tepat untuk menghitung mundur anggaran harianmu.",
  "target_balance": "Saldo Target",
  "target_day_days_from_today": "Hari Target (hari dari sekarang)",
  "update_goal_pin": "Perbarui Pin Target",
  "edit_entry": "Ubah Catatan",
  "title": "Judul",
  "amount": "Jumlah",
  "category": "Kategori",
  "delete": "Hapus",
  "add_asset": "Tambah Aset",
  "custom_ticker": "Ticker kustom",
  "market": "Pasar",
  "idx_jk": "IDX (.JK)",
  "us_global": "AS / Global",
  "crypto": "Kripto",
  "ticker_symbol": "Simbol ticker",
  "target_weight_pct_optional": "Bobot target % (opsional)",
  "manual_fallback_price_optional": "Harga manual / cadangan (opsional)",
  "initial_position_optional": "Posisi awal (opsional)",
  "by_amount_rp": "Berdasarkan Nominal (Rp)",
  "by_units_lots": "Berdasarkan Unit/Lot",
  "investment_amount_rp": "Nominal investasi (Rp)",
  "quantity": "Jumlah",
  "unit": "Satuan",
  "shares": "Lembar",
  "lots_1_lot_100_shares": "Lot (1 lot = 100 lembar)",
  "leave_empty_to_add_the_asset_without_a_position": "Kosongkan untuk menambah aset tanpa posisi.",
  "type_a_symbol_idx_tickers_get_jk_automatically": "Ketik simbol — ticker IDX otomatis diberi .JK.",
  "edit_wishlist_item": "Ubah Item Keinginan",
  "item_name": "Nama Item",
  "estimated_cost": "Perkiraan Biaya",
  "days_from_today": "Hari dari Sekarang",
  "target_date": "Tanggal Target",
  "update_item": "Perbarui Item",
  "15_second_timeline_setup": "Atur Garis Waktu dalam 15 Detik",
  "load_a_realistic_profile_instantly_or_type_your_": "Muat profil realistis seketika atau ketik angka awalmu sendiri:",
  "allowance": "Uang Saku",
  "jakarta_idr": "Jakarta IDR",
  "variable": "Variabel",
  "current_liquid_balance": "Saldo Tunai Saat Ini",
  "monthly_income_2": "Pemasukan Bulanan",
  "biggest_daily_habit_e_g_coffee_plus_lunch": "Kebiasaan Harian Terbesar (mis. Kopi + Makan Siang)",
  "generate_my_timeline": "Buat Garis Waktuku",
  "saved": "Tersimpan",
  "undo": "Urungkan",
  "skip": "Lewati",
  "back": "Kembali",
  "next": "Lanjut",
  "ph_25rb_plus_12rb": "25rb + 12rb",
  "ph_what_was_this_for_q": "Untuk apa ini?",
  "ph_5_lot_bbca_jk_9850_or_0_05_btc": "5 lot BBCA.JK @ 9850  atau  0,05 BTC",
  "ph_fee_optional_e_g_8_5rb": "Biaya (opsional) mis. 8,5rb",
  "ph_e_g_85rb_per_day": "mis. 85rb per hari",
  "ph_planned_item_e_g_anc_headphones": "Item yang direncanakan (mis. Headphone ANC)",
  "ph_e_g_1_5jt": "mis. 1,5jt",
  "ph_e_g_9_5jt": "mis. 9,5jt",
  "ph_name_e_g_rent": "Nama (mis. Sewa Kos)",
  "ph_monthly_cost": "Biaya bulanan",
  "ph_e_g_65rb": "mis. 65rb",
  "ph_email": "Email",
  "ph_password": "Kata sandi",
  "ph_search_popular_assets": "Cari aset populer…",
  "ph_e_g_bbni_or_aapl": "mis. BBNI atau AAPL",
  "ph_0": "0",
  "ph_e_g_9850": "mis. 9850",
  "ph_e_g_50000": "mis. 50000",
  "ph_e_g_0_5": "mis. 0,5",
  "ti_account": "Akun",
  "ti_switch_currency": "Ganti mata uang",
  "ti_switch_language": "Ganti bahasa",
  "ti_switch_theme": "Ganti tema",
  "ti_privacy_mask": "Sembunyikan nominal",
  "ti_settings": "Pengaturan",
  "ti_tap_to_edit_protected_floor": "Ketuk untuk ubah Batas Aman",
  "ti_tap_to_type_an_exact_goal_pin": "Ketuk untuk mengetik Pin Target yang tepat",
  "ti_lock_or_unlock_dragging_the_goal_pin": "Kunci atau buka geseran Pin Target",
  "ti_open_invest_and_lab": "Buka Investasi & Lab",
  "ti_save_current_entry_as_a_habit_chip": "Simpan catatan ini sebagai chip kebiasaan",
  "ti_replay_the_invest_and_lab_guided_tour": "Putar ulang tur Investasi & Lab",
  "ti_fetch_live_market_prices": "Ambil harga pasar terkini",
  "ti_remove_asset": "Hapus aset",
  "ti_proportionally_rescale_the_three_buckets_to_tota": "Skalakan ketiga pos secara proporsional hingga total 100%",
  "Undone": "Dibatalkan",
  "Indonesia (IDX)": "Indonesia (IDX)",
  "International / US stocks & ETFs": "Saham & ETF Internasional / AS",
  "No assets yet": "Belum ada aset",
  "Added": "Ditambahkan",
  "Tap again to remove": "Ketuk lagi untuk menghapus",
  "Remove asset": "Hapus aset",
  "No trades yet": "Belum ada transaksi",
  "Enter a ticker symbol": "Masukkan simbol ticker",
  "That ticker looks invalid": "Ticker itu tampak tidak valid",
  "is already tracked": "sudah dilacak",
  "Asset added": "Aset ditambahkan",
  "Asset removed": "Aset dihapus",
  "Add an asset first to fetch prices": "Tambahkan aset dulu untuk mengambil harga",
  "No matching assets — use a custom ticker below": "Tidak ada aset yang cocok — pakai ticker kustom di bawah",
  "Add an asset to see the model at work.": "Tambahkan aset untuk melihat model bekerja.",
  "manual price": "harga manual",
  "Comparing returns": "Membandingkan imbal hasil",
  "Money you never want the timeline to dip below. A breach warning appears if the forecast crosses it.": "Uang yang tidak ingin kamu biarkan turun di bawahnya. Peringatan muncul jika prakiraan melewatinya.",
  "Date passed": "Tanggal terlewat",
  "Offline — using cached market prices": "Offline — memakai harga pasar tersimpan",
  "Could not refresh quotes — keeping cached prices": "Gagal menyegarkan harga — memakai harga tersimpan",
  "Goal Pin is locked — tap 🔒 Pin Locked to move it": "Pin Target terkunci — ketuk 🔒 Pin Terkunci untuk menggesernya",
  "Enter an amount first": "Masukkan jumlah dulu",
  "JSON backup downloaded": "Cadangan JSON diunduh",
  "CSV ledger downloaded": "Buku kas CSV diunduh",
  "Download blocked here — copied to clipboard instead": "Unduhan diblokir — disalin ke papan klip",
  "This WebView blocked the download — open the app in a full browser to export": "WebView ini memblokir unduhan — buka aplikasi di browser penuh untuk ekspor",
  "Could not read that file": "Tidak dapat membaca file itu",
  "That file is not a valid MyUang backup": "File itu bukan cadangan MyUang yang valid",
  "Sign in so your changes are saved to your account": "Masuk agar perubahanmu tersimpan di akunmu",
  "Account ready. Your portfolio is saved ☁️": "Akun siap. Portofoliomu tersimpan ☁️",
  "Something went wrong. Please try again.": "Terjadi kesalahan. Silakan coba lagi.",
  "Signed out": "Berhasil keluar",
  "Enter a balance or income first": "Masukkan saldo atau pemasukan dulu",
  "End date must be on/after the start date": "Tanggal selesai harus sama atau setelah tanggal mulai",
  "Fill in a title and amount first, then tap + Habit": "Isi judul dan jumlah dulu, lalu ketuk + Kebiasaan",
  "You already spent today": "Kamu sudah belanja hari ini",
  "Already claimed today": "Sudah diklaim hari ini",
  "Enter a valid amount": "Masukkan jumlah yang valid",
  "Add a name and cost for the wish": "Isi nama dan biaya untuk keinginan",
  "Enter a valid cost": "Masukkan biaya yang valid",
  "Add a name and monthly cost": "Isi nama dan biaya bulanan",
  "Enter a USD → IDR rate, e.g. 16.000": "Masukkan kurs USD → IDR, mis. 16.000",
  "Loading your portfolio…": "Memuat portofoliomu…",
  "Goal Pin moved": "Pin Target dipindah",
  "Backup imported": "Cadangan diimpor",
  "Starter timeline loaded": "Garis waktu awal dimuat",
  "Goal Pin updated": "Pin Target diperbarui",
  "Habit removed": "Kebiasaan dihapus",
  "Habit chip saved": "Chip kebiasaan disimpan",
  "Floor raised by savings share": "Batas Aman dinaikkan sebesar porsi tabungan",
  "No-spend day claimed +25 XP": "Hari tanpa belanja diklaim +25 XP",
  "Entry updated": "Catatan diperbarui",
  "Entry deleted": "Catatan dihapus",
  "Model reset to defaults": "Model dikembalikan ke bawaan",
  "Capital split locked at 100.00%": "Pembagian modal dikunci di 100,00%",
  "Wish added to the timeline": "Keinginan ditambahkan ke garis waktu",
  "Wishlist item updated": "Item keinginan diperbarui",
  "Wish removed": "Keinginan dihapus",
  "Bill added": "Tagihan ditambahkan",
  "Subscription added": "Langganan ditambahkan",
  "Removed": "Dihapus",
  "FX rate updated": "Kurs diperbarui",
  "All data cleared. Starting at Rp 0": "Semua data dihapus. Mulai dari Rp 0",
  "Reset to demo data": "Direset ke data demo",
  "Subscription will stop on that date": "Langganan akan berhenti pada tanggal itu",
  "Disable date cleared": "Tanggal nonaktif dihapus",
  "Total Net Worth": "Total Kekayaan Bersih",
  "Pin Locked": "Pin Terkunci",
  "Pin Free": "Pin Bebas",
  "0% (Baseline)": "0% (Acuan)",
  "Stress test": "Uji tekanan",
  "Today": "Hari ini",
  "Yesterday": "Kemarin",
  "vs today": "vs hari ini",
  "Net Worth": "Kekayaan Bersih",
  "Log Income & Lift Timeline": "Catat Pemasukan & Angkat Garis Waktu",
  "Log Expense & Bend Timeline": "Catat Pengeluaran & Bengkokkan Garis Waktu",
  "✅ Claimed today": "✅ Diklaim hari ini",
  "✨ Claim No-Spend Day": "✨ Klaim Hari Tanpa Belanja",
  "Nothing here yet — log your first entry above.": "Belum ada apa pun — catat entri pertamamu di atas.",
  "No wishes yet — add one to see how it bends your timeline.": "Belum ada keinginan — tambahkan satu untuk melihat dampaknya pada garis waktu.",
  "No bills yet.": "Belum ada tagihan.",
  "No subscriptions yet.": "Belum ada langganan.",
  "Goal impact": "Dampak ke target",
  "Log Buy": "Catat Beli",
  "Log Sell": "Catat Jual",
  "Type a trade — price is optional (uses the latest cached price).": "Ketik transaksi — harga opsional (memakai harga tersimpan terbaru).",
  "Fix total to 100.00%": "Perbaiki total menjadi 100,00%",
  "Apply Split (100.00%)": "Terapkan Pembagian (100,00%)",
  "Tap again to erase everything": "Ketuk lagi untuk menghapus semuanya",
  "Tap again to confirm reset": "Ketuk lagi untuk konfirmasi reset",
  "Refreshing…": "Menyegarkan…",
  "↻ Refresh Quotes": "↻ Segarkan Harga",
  "Finish": "Selesai",
  "Next": "Lanjut",
  "Hover or tap chart to compare returns": "Arahkan atau ketuk grafik untuk membandingkan imbal hasil",
  "Explainer": "Penjelasan",
  "Signed in": "Masuk",
  "Sync Error": "Gagal Sinkron",
  "Offline": "Offline",
  "Saving...": "Menyimpan...",
  "Synced": "Tersinkron",
  "Sign In": "Masuk",
  "Adjust Liquid Balance": "Ubah Saldo Tunai",
  "Protected Floor": "Batas Aman Terkunci",
  "Reset to Demo Data": "Reset ke Data Demo",
  "Clear All Data (Start at Rp 0)": "Hapus Semua Data (Mulai dari Rp 0)",
  "Sign in to save your portfolio. Until then, changes only last while this page stays open.": "Masuk untuk menyimpan portofoliomu. Sebelum itu, perubahan hanya bertahan selama halaman ini terbuka.",
  "✅ Your portfolio is saved to your account.": "✅ Portofoliomu tersimpan di akunmu.",
  "⚠️ Your latest changes are not saved to your account yet. See the account message below.": "⚠️ Perubahan terbarumu belum tersimpan di akunmu. Lihat pesan akun di bawah.",
  "Saving your portfolio to your account…": "Menyimpan portofoliomu ke akunmu…",
  "Needs": "Kebutuhan",
  "Wants": "Keinginan",
  "Income": "Pemasukan",
  "Expense": "Pengeluaran",
  "Savings": "Tabungan",
  "CALM": "TENANG",
  "TURBULENT": "BERGEJOLAK",
  "bullish": "bullish",
  "bearish": "bearish",
  "closed position": "posisi ditutup",
  "to payday": "menuju gajian",
  "Cost basis": "Harga pokok",
  "Bills": "Tagihan",
  "Subs": "Langganan",
  "per month": "per bulan",
  "Next payday": "Gajian berikutnya",
  "Floor breach in": "Batas Aman tertembus dalam",
  "scheduled event": "kejadian terjadwal",
  "scheduled events": "kejadian terjadwal",
  "Day": "Hari",
  "days": "hari",
  "day": "hari",
  "asset": "aset",
  "assets": "aset",
  "of 7 days spend-free": "dari 7 hari tanpa belanja",
  "goal": "target",
  "week": "minggu",
  "Portfolio": "Portofolio",
  "No open holdings yet": "Belum ada aset terbuka",
  "UPTREND": "TREN NAIK",
  "DOWNTREND": "TREN TURUN",
  "MIXED": "CAMPURAN",
  "HOLD": "TAHAN",
  "on track": "sesuai jalur",
  "trim": "hemat",
  "by": "pada",
  "Step": "Langkah",
  "of": "dari",
  "Goal Pin": "Pin Target",
  "Leave empty to add the asset without a position.": "Kosongkan untuk menambah aset tanpa posisi.",
  "Amount must be above 0": "Nominal harus lebih dari 0",
  "Quantity must be above 0": "Jumlah harus lebih dari 0",
  "Quantity too small": "Jumlah terlalu kecil",
  "Live price will be fetched to size the position.": "Harga terkini akan diambil untuk menghitung posisi.",
  "Enter a manual price to size the position.": "Masukkan harga manual untuk menghitung posisi.",
  "Enter a manual price to size the position": "Masukkan harga manual untuk menghitung posisi",
  "Position added": "Posisi ditambahkan",
  "Couldn't get a price — asset added without a position": "Harga tidak tersedia — aset ditambahkan tanpa posisi",
  "Crypto is traded in coins, not lots": "Kripto diperdagangkan per koin, bukan lot",
  "Lots only apply to IDX stocks": "Lot hanya berlaku untuk saham IDX"
 }
};
/* I18N:END */

let LANG = 'en';
let appliedLang = null;

/** Look up a dictionary key in the active language (falls back to English, then the key). */
function t(key) {
  return (I18N[LANG] && I18N[LANG][key]) || (I18N.en && I18N.en[key]) || key;
}

const MONTHS_ID = { Jan: 'Jan', Feb: 'Feb', Mar: 'Mar', Apr: 'Apr', May: 'Mei', Jun: 'Jun', Jul: 'Jul', Aug: 'Agu', Sep: 'Sep', Oct: 'Okt', Nov: 'Nov', Dec: 'Des' };

/** Short date ("Dec 3" / "3 Des"), month names follow the active language. */
function formatShortDate(iso) {
  const s = formatShortDateEn(iso);
  if (LANG !== 'id' || !s) return s;
  const m = /^([A-Za-z]{3}) (\d{1,2})$/.exec(s);
  return m ? `${m[2]} ${MONTHS_ID[m[1]] || m[1]}` : s;
}

const plural = (n, one, many) => (n === 1 ? one : many);
const TR_RULES = [
  [/^(Bought|Sold) (\S+)( • cash updated)?$/, (m) => `${m[1] === 'Bought' ? 'Membeli' : 'Menjual'} ${m[2]}${m[3] ? ' • tunai diperbarui' : ''}`],
  [/^Logged (.+)$/, (m) => `Dicatat ${m[1]}`],
  [/^Income (.+)$/, (m) => `Pemasukan ${m[1]}`],
  [/^Preset: (.+)$/, (m) => `Preset: ${tr(m[1])}`],
  [/^Live history loaded for (.+)$/, (m) => `Riwayat langsung dimuat untuk ${m[1]}`],
  [/^Signed in as (.+)$/, (m) => `Masuk sebagai ${m[1]}`],
  [/^(.+) is still ahead$/, (m) => `${m[1]} masih di depan`],
  [/^(.+): spent (.+)$/, (m) => `${m[1]}: terpakai ${m[2]}`],
  [/^(.+): no spending logged$/, (m) => `${m[1]}: belum ada pengeluaran`],
  [/^Targets total (.+) — aim for 100%$/, (m) => `Total target ${m[1]} — usahakan 100%`],
  [/^Day \+(\d+): (.+)$/, (m) => `Hari +${m[1]}: ${m[2]}`],
  [/^(\d+)d to payday$/, (m) => `${m[1]} hari menuju gajian`],
  [/^Next payday (.+) • in (\d+) days?$/, (m) => `Gajian berikutnya ${m[1]} • ${m[2]} hari lagi`],
  [/^Next payday —$/, () => 'Gajian berikutnya —'],
  [/^(\d+) scheduled events?$/, (m) => `${m[1]} kejadian terjadwal`],
  [/^(\d+) of 7 days spend-free( • goal (\d+)\/week)?$/, (m) => `${m[1]} dari 7 hari tanpa belanja${m[2] ? ` • target ${m[3]}/minggu` : ''}`],
  [/^(\d+) assets?$/, (m) => `${m[1]} aset`],
  [/^(\d+) days? \/ week$/, (m) => `${m[1]} hari / minggu`],
  [/^(\d+|999\+) days$/, (m) => `${m[1]} hari`],
  [/^Bills (.+) • Subs (.+) per month$/, (m) => `Tagihan ${m[1]} • Langganan ${m[2]} per bulan`],
  [/^Floor breach in (\d+)d \((.+)\)$/, (m) => `Batas Aman tertembus dalam ${m[1]} hari (${m[2]})`],
  [/^Goal impact: (.+)$/, (m) => `Dampak ke target: ${m[1].replace(/(\d+)d$/, '$1 hr')}`],
  [/^(.+) vs today$/, (m) => `${m[1]} vs hari ini`],
  [/^Pace: (.+)\/day$/, (m) => `Laju: ${m[1]}/hari`],
  [/^Net: (.+)$/, (m) => `Bersih: ${m[1]}`],
  [/^Today • (.+)$/, (m) => `Hari ini • ${m[1]}`],
  [/^Net worth (.+)$/, (m) => `Kekayaan bersih ${m[1]}`],
  [/^Liquid (.+) \+ Invested (.+)$/, (m) => `Tunai ${m[1]} + Investasi ${m[2]}`],
  [/^Step (\d+) of (\d+)$/, (m) => `Langkah ${m[1]} dari ${m[2]}`],
  [/^Cost basis (.+)$/, (m) => `Harga pokok ${m[1]}`],
  [/^(.+) ▾$/, (m) => `${tr(m[1])} ▾`],
  [/^(.+)\/day$/, (m) => `${m[1]}/hari`],
  [/^(.+)\/mo$/, (m) => `${m[1]}/bln`],
  [/^🎯 (.+) by (.+) • trim (.+)\/day$/, (m) => `🎯 ${m[1]} pada ${m[2]} • hemat ${m[3]}/hari`],
  [/^🎯 (.+) by (.+) • on track \(\+(.+)\)$/, (m) => `🎯 ${m[1]} pada ${m[2]} • sesuai jalur (+${m[3]})`],
  [/^📈 Portfolio: (UPTREND|DOWNTREND|MIXED) \((\d+)\/(\d+) Bullish\) • (.+?)( unrealized)?$/, (m) => `📈 Portofolio: ${tr(m[1])} (${m[2]}/${m[3]} Bullish) • ${m[4]}${m[5] ? ' belum terealisasi' : ''}`],
  [/^📈 Portfolio: No open holdings yet$/, () => '📈 Portofolio: Belum ada aset terbuka'],
  [/^(.+)% • (over|short) by (.+)%$/, (m) => `${m[1]}% • ${m[2] === 'over' ? 'lebih' : 'kurang'} ${m[3]}%`],
  [/^Custom cap (.+)\/day → routine pace (.+)\/day$/, (m) => `Batas kustom ${m[1]}/hari → laju rutin ${m[2]}/hari`],
  [/^Auto pace from your last 30 days → (.+)\/day$/, (m) => `Laju otomatis dari 30 hari terakhir → ${m[1]}/hari`],
  [/^(.+) • ([a-z ]+)$/, (m) => `${m[1]} • ${tr(m[2])}`],
  [/^(.+)% (bullish|bearish) cross$/, (m) => `${m[1]}% persilangan ${m[2]}`],
  [/^(.+) • (CALM|TURBULENT)$/, (m) => `${m[1]} • ${tr(m[2])}`],
  [/^off from (.+)$/, (m) => `nonaktif mulai ${m[1]}`],
  [/^• day (\d+)$/, (m) => `• tanggal ${m[1]}`],
  [/^in (\d+)d • (.+)$/, (m) => `dalam ${m[1]} hr • ${m[2]}`],
  [/^([+-][\d.]+%) Stress test$/, (m) => `${m[1]} Uji tekanan`],
  [/^([+-][\d.]+%) (.+)$/, (m) => `${m[1]} ${tr(m[2])}`],
];

/** Translate a dynamic English string (exact dictionary hit first, then template rules). */
function tr(text) {
  if (LANG === 'en' || typeof text !== 'string' || !text) return text;
  const hit = I18N.id[text];
  if (hit) return hit;
  for (const [re, fn] of TR_RULES) {
    const m = re.exec(text);
    if (m) { m.input = text; const out = fn(m); if (out !== text) return out; }
  }
  return text;
}

function applyLanguage() {
  if (typeof document === 'undefined') return;
  if (document.documentElement && typeof document.documentElement.setAttribute === 'function') document.documentElement.setAttribute('lang', LANG);
  const nodes = document.querySelectorAll ? document.querySelectorAll('[data-i18n], [data-i18n-placeholder], [data-i18n-title]') : [];
  nodes.forEach((el) => {
    const d = el.dataset || {};
    if (d.i18n) el.textContent = t(d.i18n);
    if (d.i18nPlaceholder) el.placeholder = t(d.i18nPlaceholder);
    if (d.i18nTitle) el.setAttribute('title', t(d.i18nTitle));
  });
  const id = LANG === 'id';
  $('langOptEn').classList.toggle('on', !id);
  $('langOptId').classList.toggle('on', id);
  $('langToggleBtn').setAttribute('aria-label', id ? 'Ganti bahasa antara EN dan ID' : 'Switch language between EN and ID');
  $('langToggleBtn').setAttribute('title', id ? 'Ganti bahasa' : 'Switch language');
  $('setLangEnBtn').classList.toggle('active', !id);
  $('setLangIdBtn').classList.toggle('active', id);
  $('setLangEnBtn').setAttribute('aria-pressed', String(!id));
  $('setLangIdBtn').setAttribute('aria-pressed', String(id));
}

function setLanguage(lang) {
  const next = lang === 'id' ? 'id' : 'en';
  LANG = next;
  commit(null, () => { us().language = next; });
}

/* rAF scheduler: one frame, many keyed jobs (latest job per key wins) */
const pendingJobs = new Map();
let rafId = 0;
function schedule(key, fn) {
  pendingJobs.set(key, fn);
  if (rafId) return;
  rafId = requestAnimationFrame(() => {
    rafId = 0;
    const jobs = Array.from(pendingJobs.values());
    pendingJobs.clear();
    jobs.forEach((job) => job());
  });
}

/* ========================================================================== */
/* Persistence helpers, undo, toast                                            */
/* ========================================================================== */

/** Persist display prefs on the device and queue the account push; remind signed-out users that edits aren't saved. */
function save() {
  persistState(state);
  noteDataChange();
}

function toast(msg, undoSnap = null, ms = 4200) {
  $('toastMessage').textContent = tr(msg);
  undoSnapshot = undoSnap;
  $('toastUndoBtn').style.display = undoSnap ? '' : 'none';
  $('appToast').classList.add('show');
  clearTimeout(toastTimer);
  toastTimer = setTimeout(() => $('appToast').classList.remove('show'), ms);
}

function hideToast() {
  $('appToast').classList.remove('show');
}

function undo() {
  if (!undoSnapshot) return;
  try {
    state = normalizeState(JSON.parse(undoSnapshot));
  } catch (err) {
    return;
  }
  undoSnapshot = null;
  refreshMarket();
  save();
  renderAll();
  toast('Undone');
}

/** Mutate state, persist, repaint. `label` shows a toast (with Undo unless opts.undo === false). */
function commit(label, mutator, opts = {}) {
  const snap = JSON.stringify(state);
  mutator();
  if (opts.market) refreshMarket();
  save();
  renderAll();
  if (label) toast(label, opts.undo === false ? null : snap);
}

/* ========================================================================== */
/* Market cache                                                                */
/* ========================================================================== */

const trackedAsset = (ticker) => (state.assets || []).find((a) => a.ticker === ticker) || null;

function assetTypeFor(ticker) {
  const tracked = trackedAsset(ticker);
  if (tracked && tracked.assetType) return tracked.assetType;
  const t = state.investmentTrades.find((x) => x.ticker === ticker && x.assetType);
  if (t) return t.assetType;
  if (market[ticker] && market[ticker].assetType) return market[ticker].assetType;
  if (/\.JK$/i.test(ticker)) return 'IDX';
  if (CRYPTO_SET.has(ticker)) return 'CRYPTO';
  return 'US';
}

/**
 * One market entry per tracked asset (state.assets) and traded ticker, any number of them.
 * Source precedence: live closes (proxy) > stored/manual price > offline seed history (the
 * original BBCA.JK / NVDA / BTC demo series) > the asset's own trade prices > empty (price 0).
 */
function buildMarket(cfg, base = market) {
  const f = fxr();
  const seed = createSeedMarketCache(f, undefined, cfg);
  const out = {};
  const wanted = new Map();
  for (const a of state.assets || []) wanted.set(a.ticker, a);
  for (const t of state.investmentTrades) if (t.ticker && !wanted.has(t.ticker)) wanted.set(t.ticker, null);

  for (const [ticker, asset] of wanted) {
    const type = (asset && asset.assetType) || assetTypeFor(ticker);
    const native = (asset && asset.nativeCurrency) || (type === 'IDX' ? 'IDR' : 'USD');
    const prev = base && base[ticker];
    if (prev && prev.source === 'live' && Array.isArray(prev.dailyCloses) && prev.dailyCloses.length) {
      out[ticker] = {
        ...hydrateTickerPrediction(ticker, type, prev.nativeCurrency || native, prev.dailyCloses, f, cfg),
        source: 'live',
        dailyCloses: prev.dailyCloses,
      };
      continue;
    }
    const manual = asset && asset.manualPrice > 0 ? asset.manualPrice : 0;
    if (manual > 0) {
      out[ticker] = createFallbackMarketEntry(ticker, type, native, manual, f, cfg);
      continue;
    }
    if (seed[ticker]) { out[ticker] = seed[ticker]; continue; }
    const trades = state.investmentTrades.filter((t) => t.ticker === ticker && t.pricePerUnitIDR > 0)
      .sort((a, b) => (a.date < b.date ? -1 : a.date > b.date ? 1 : 0));
    if (trades.length) {
      const closes = trades.map((t) => ({ date: t.date, close: native === 'USD' ? t.pricePerUnitIDR / f : t.pricePerUnitIDR }));
      out[ticker] = { ...hydrateTickerPrediction(ticker, type, native, closes, f, cfg), dailyCloses: closes };
    } else {
      out[ticker] = createFallbackMarketEntry(ticker, type, native, 0, f, cfg);
    }
  }
  return out;
}

function refreshMarket() {
  market = buildMarket(us().predictorConfig);
  previewMarket = null;
  persistMarketCache(market, fxr());
}

async function syncMarketQuotes(tickers = null, silent = false) {
  try {
    const res = await refreshMarketQuotes(state, market, tickers ? { tickers } : {});
    if (res.ok) {
      // merge only what this call refreshed: concurrent syncs (several assets added quickly) must not overwrite each other
      const merged = { ...market };
      for (const tk of res.updatedTickers || Object.keys(res.marketCache)) merged[tk] = res.marketCache[tk];
      market = buildMarket(us().predictorConfig, merged);
      previewMarket = null;
      persistMarketCache(market, fxr());
      save();
      renderAll();
      if (!silent) toast(res.message);
    } else if (!silent) {
      toast(res.message || 'Could not refresh quotes — keeping cached prices');
    }
    return res;
  } catch (err) {
    if (!silent) toast('Offline — using cached market prices');
    return { ok: false };
  }
}

/* ========================================================================== */
/* Derivation                                                                  */
/* ========================================================================== */

/** Stress settings in force (live preview while typing, else committed). */
function currentStress() {
  const base = us().subStress || {};
  return { ...base, ...(preview.subStress || {}) };
}

function overrides() {
  return {
    horizonDays: us().horizonDays,
    subStress: currentStress(),
    ...(preview.targetGoal ? { targetGoal: preview.targetGoal } : {}),
  };
}

function recompute() {
  const m = previewMarket || market;
  const tl = deriveTimeline(state, m, overrides());
  const pf = derivePortfolio(state, m);
  const tele = deriveTelemetry(state, tl, pf);
  derived = { tl, pf, tele };
}

const isNetWorth = () => us().timelineViewMode === 'networth';

/* ========================================================================== */
/* Date helpers                                                                */
/* ========================================================================== */

function dayOfWeekMondayFirst(iso) {
  const [y, m, d] = iso.split('-').map(Number);
  return (new Date(y, m - 1, d).getDay() + 6) % 7;
}

function daysInMonthOf(y, m1) {
  return new Date(y, m1, 0).getDate();
}

/* ========================================================================== */
/* RENDER: header, hero                                                        */
/* ========================================================================== */

function getChartPalette() {
  const dark = !state || us().theme !== 'light';
  return {
    dark,
    grid: dark ? 'rgba(148, 163, 184, 0.12)' : '#EEF2F7',
    axisText: dark ? '#64748B' : '#94A3B8',
    crosshair: dark ? '#E2E8F0' : '#0F172A',
    dotStroke: dark ? '#131926' : '#FFFFFF',
    todayLine: dark ? 'rgba(148, 163, 184, 0.28)' : '#CBD5E1',
    ghost: dark ? '#64748B' : '#94A3B8',
    emerald: '#10B981',
    indigo: '#6366F1',
    cyan: '#38BDF8',
    amber: '#F59E0B',
    coral: '#F43F5E',
  };
}

/** Apply the theme to the DOM first (so it can never be blocked by a render error), then persist + repaint. */
function setTheme(next) {
  const theme = next === 'light' ? 'light' : 'dark';
  commit(null, () => { us().theme = theme; applyTheme(); });
}

function applyTheme() {
  const theme = us().theme === 'light' ? 'light' : 'dark';
  if (typeof document !== 'undefined') {
    if (document.documentElement && typeof document.documentElement.setAttribute === 'function') {
      document.documentElement.setAttribute('data-theme', theme);
    }
    if (document.body && typeof document.body.setAttribute === 'function') {
      document.body.setAttribute('data-theme', theme);
    }
    const meta = document.querySelector && document.querySelector('meta[name="theme-color"]');
    if (meta && typeof meta.setAttribute === 'function') {
      meta.setAttribute('content', theme === 'dark' ? '#0B0F17' : '#F7F9FC');
    }
  }
  const btn = $('themeToggleBtn');
  if (btn) {
    btn.textContent = theme === 'dark' ? '☀️' : '🌙';
    btn.setAttribute('aria-label', theme === 'dark' ? 'Switch to light theme' : 'Switch to dark theme');
  }
}

function renderHeader() {
  applyTheme();
  const usd = ccy() === 'USD';
  $('ccyOptIdr').classList.toggle('on', !usd);
  $('ccyOptUsd').classList.toggle('on', usd);
  const masked = us().privacyMask;
  $('privacyToggleBtn').classList.toggle('active', masked);
  $('privacyToggleBtn').setAttribute('aria-pressed', String(masked));
  $('loggerCurrencyPrefix').textContent = usd ? '$' : 'Rp';
  $('capCurrencyPrefix').textContent = usd ? '$' : 'Rp';
  $('loggerAmountInput').placeholder = usd ? '12.50 + 3' : '25rb + 12rb';
}

function renderHero() {
  const { tl, pf } = derived;
  const nw = isNetWorth();
  const liquid = us().liquidBalance;
  const floor = us().lockedFloor;

  $('viewLiquidBtn').classList.toggle('active', !nw);
  $('viewNetWorthBtn').classList.toggle('active', nw);
  $('viewLiquidBtn').setAttribute('aria-pressed', String(!nw));
  $('viewNetWorthBtn').setAttribute('aria-pressed', String(nw));

  $('heroLabel').textContent = t(nw ? 'total_net_worth' : 'liquid_balance');
  $('heroBalanceDisplay').textContent = money(nw ? liquid + pf.includedValueIDR : liquid);
  $('heroSubline').textContent = tr(nw
    ? `Liquid ${compact(liquid)} + Invested ${compact(pf.includedValueIDR)}`
    : pf.includedValueIDR > 0 ? `Net worth ${compact(liquid + pf.includedValueIDR)}` : '');

  $('floorAmountDisplay').textContent = money(floor);
  const cushion = liquid - floor;
  const badge = $('floorStatusBadge');
  badge.className = 'floor-badge' + (cushion < 0 ? ' coral' : cushion < Math.max(1, floor) * 0.15 ? ' amber' : '');

  const safe = tl.safeToSpendToday;
  const burn = tl.routineDailyBurn;
  const pill = $('safeToSpendPill');
  pill.className = 'compass-pill' + (safe <= 0 ? ' coral' : burn > 0 && safe < burn * 0.7 ? ' amber' : '');
  $('safeToSpendValue').textContent = `${money(safe)}/day`;
  $('safeToSpendSub').textContent = tr(`${tl.daysUntilPayday}d to payday`);
}

/* ========================================================================== */
/* RENDER: chart                                                               */
/* ========================================================================== */

function liquidAt(off) {
  const { tl } = derived;
  if (off < 0) {
    const p = tl.pastPoints[off + PAST_DAYS];
    return p ? p.balance : tl.pastPoints[0].balance;
  }
  const p = tl.futurePoints[Math.min(off, tl.futurePoints.length - 1)];
  return p.balance;
}

function valueAt(off) {
  const { tl } = derived;
  if (isNetWorth() && off >= 0) return tl.totalNetWorthCurve[Math.min(off, tl.totalNetWorthCurve.length - 1)];
  return liquidAt(off);
}

const xOf = (off) => geo.x0 + ((off + PAST_DAYS) / (geo.h + PAST_DAYS)) * (geo.x1 - geo.x0);
const yOf = (v) => geo.y1 - ((v - geo.dMin) / (geo.dMax - geo.dMin)) * (geo.y1 - geo.y0);
const valOfY = (y) => geo.dMin + ((geo.y1 - y) / (geo.y1 - geo.y0)) * (geo.dMax - geo.dMin);
const offOfX = (x) => clamp(Math.round(((x - geo.x0) / (geo.x1 - geo.x0)) * (geo.h + PAST_DAYS) - PAST_DAYS), -PAST_DAYS, geo.h);

const f1 = (n) => (Math.round(n * 10) / 10).toFixed(1);
function pathOf(points) {
  return points.map((p, i) => `${i ? 'L' : 'M'}${f1(p[0])} ${f1(p[1])}`).join(' ');
}

function renderChart() {
  if (!derived) return;
  const { tl } = derived;
  const pal = getChartPalette();
  const nw = isNetWorth();
  const h = tl.horizon;
  geo.h = h;
  geo.x1 = geo.W - PLOT.rightPad;

  const pinCfg = tl.pin;
  const floor = us().lockedFloor;

  /* domain */
  let lo = Infinity;
  let hi = -Infinity;
  const take = (v) => { if (Number.isFinite(v)) { lo = Math.min(lo, v); hi = Math.max(hi, v); } };
  tl.pastPoints.forEach((p) => take(p.balance));
  tl.futurePoints.forEach((p) => take(p.balance));
  if (us().ghostEnabled) tl.ghostPoints.forEach((p) => take(p.balance));
  if (tl.baselinePoints) tl.baselinePoints.forEach((p) => take(p.balance));
  take(floor);
  if (nw) {
    for (let i = 0; i <= h; i++) {
      take(tl.totalNetWorthCurve[i]);
      take(tl.futurePoints[i].balance + tl.investedUpper1Sigma[i]);
      take(tl.futurePoints[i].balance + tl.investedLower1Sigma[i]);
    }
  }
  take(pinCfg.targetBalance);
  const span = hi - lo;
  const pad = span > 0 ? span * 0.1 : Math.abs(hi) * 0.05 + 1;
  geo.dMin = lo - pad;
  geo.dMax = hi + pad;

  /* grid + y labels */
  let grid = '';
  for (let i = 0; i <= 3; i++) {
    const v = geo.dMin + ((geo.dMax - geo.dMin) * i) / 3;
    const y = yOf(v);
    grid += `<line x1="${geo.x0}" x2="${geo.x1}" y1="${f1(y)}" y2="${f1(y)}" stroke="${pal.grid}" stroke-width="1"/>`;
    grid += `<text x="${geo.x0 - 6}" y="${f1(y + 3)}" text-anchor="end" fill="${pal.axisText}" font-family="Space Grotesk, sans-serif" font-size="9.5" font-weight="600">${esc(compact(v))}</text>`;
  }
  $('svgGridGroup').innerHTML = grid;

  /* x labels */
  const xs = [-PAST_DAYS, 0, Math.round(h / 3), Math.round((2 * h) / 3), h];
  $('svgXAxisGroup').innerHTML = xs.map((off, i) => {
    const anchor = i === 0 ? 'start' : i === xs.length - 1 ? 'end' : 'middle';
    const label = off === 0 ? 'Today' : formatShortDate(addDaysISO(tl.today, off));
    return `<text x="${f1(xOf(off))}" y="${geo.y1 + 20}" text-anchor="${anchor}" fill="${pal.axisText}" font-family="Space Grotesk, sans-serif" font-size="9.5" font-weight="600">${esc(label)}</text>`;
  }).join('');

  /* curves */
  const pastPts = tl.pastPoints.map((p) => [xOf(p.dayOffset), yOf(p.balance)]);
  const futPts = tl.futurePoints.map((p) => [xOf(p.dayOffset), yOf(p.balance)]);
  const base = geo.y1;
  $('pastCurvePath').setAttribute('d', pathOf(pastPts));
  $('pastAreaPath').setAttribute('d', `${pathOf(pastPts)} L${f1(pastPts[pastPts.length - 1][0])} ${base} L${f1(pastPts[0][0])} ${base} Z`);
  $('futureCurvePath').setAttribute('d', pathOf(futPts));
  $('futureAreaPath').setAttribute('d', `${pathOf(futPts)} L${f1(futPts[futPts.length - 1][0])} ${base} L${f1(futPts[0][0])} ${base} Z`);

  const ghost = $('ghostCurvePath');
  if (us().ghostEnabled) {
    ghost.setAttribute('d', pathOf(tl.ghostPoints.map((p) => [xOf(p.dayOffset), yOf(p.balance)])));
    ghost.setAttribute('stroke', pal.ghost);
    ghost.style.display = '';
  } else {
    ghost.style.display = 'none';
  }

  /* net-worth overlay: shaded invested band + 1-sigma confidence fan + luminous curve */
  const nwPath = $('netWorthCurvePath');
  const bandPath = $('investedBandPath');
  const cone = $('coneAreaPath');
  if (nw) {
    const total = [];
    const upper = [];
    const lower = [];
    for (let i = 0; i <= h; i++) {
      const x = xOf(i);
      const liq = tl.futurePoints[i].balance;
      total.push([x, yOf(tl.totalNetWorthCurve[i])]);
      upper.push([x, yOf(liq + tl.investedUpper1Sigma[i])]);
      lower.push([x, yOf(liq + tl.investedLower1Sigma[i])]);
    }
    nwPath.setAttribute('d', pathOf(total));
    nwPath.setAttribute('stroke', pal.dark ? pal.cyan : pal.indigo);
    const revFut = futPts.slice().reverse().map((p) => `L${f1(p[0])} ${f1(p[1])}`).join(' ');
    bandPath.setAttribute('d', `${pathOf(total)} ${revFut} Z`);
    cone.setAttribute('points', upper.concat(lower.slice().reverse()).map((p) => `${f1(p[0])},${f1(p[1])}`).join(' '));
    nwPath.style.display = '';
    bandPath.style.display = '';
    cone.style.display = '';
  } else {
    nwPath.style.display = 'none';
    bandPath.style.display = 'none';
    cone.style.display = 'none';
  }

  renderStressOverlay(futPts, pal);

  /* floor (always visible above/against Liquid Cash) */
  const floorLine = $('floorLine');
  const floorLabel = $('floorLineLabel');
  const fy = yOf(floor);
  floorLine.style.display = '';
  floorLabel.style.display = '';
  floorLine.setAttribute('x1', geo.x0);
  floorLine.setAttribute('x2', geo.x1);
  floorLine.setAttribute('y1', f1(fy));
  floorLine.setAttribute('y2', f1(fy));
  floorLabel.setAttribute('x', geo.x0 + 4);
  floorLabel.setAttribute('y', f1(fy - 5));

  /* today */
  const tx = xOf(0);
  const todayLine = $('todayLine');
  todayLine.setAttribute('x1', f1(tx));
  todayLine.setAttribute('x2', f1(tx));
  todayLine.setAttribute('y1', geo.y0);
  todayLine.setAttribute('y2', geo.y1);
  todayLine.setAttribute('stroke', pal.todayLine);
  $('todayDot').setAttribute('cx', f1(tx));
  $('todayDot').setAttribute('cy', f1(yOf(liquidAt(0))));
  $('todayDot').setAttribute('stroke', pal.dotStroke);

  /* event dots */
  geo.dots = [];
  const kindColor = { income: '#10B981', wish: '#F59E0B', sub: '#6366F1', expense: '#F43F5E', breach: '#F43F5E' };
  let dotsSvg = '';
  for (const d of tl.allEventDots) {
    if (d.dayOffset > h) continue;
    const x = xOf(d.dayOffset);
    const y = yOf(valueAt(d.dayOffset));
    geo.dots.push({ off: d.dayOffset, x, y });
    const color = kindColor[d.dotKind] || '#F43F5E';
    if (d.dotKind === 'breach') dotsSvg += `<circle cx="${f1(x)}" cy="${f1(y)}" r="10" fill="#F43F5E" opacity="0.18"/>`;
    dotsSvg += `<circle class="event-dot-node" cx="${f1(x)}" cy="${f1(y)}" r="${d.dotKind === 'breach' ? 6 : 4.5}" fill="${color}" stroke="${pal.dotStroke}" stroke-width="2"/>`;
  }
  $('svgMarkersGroup').innerHTML = dotsSvg;

  renderGoalPin();
  renderCallouts();
  if (ui.pinnedOff !== null) ui.pinnedOff = clamp(ui.pinnedOff, -PAST_DAYS, h);
  updateScrub();

  $('endBalancePreview').textContent = tr(`Day +${h}: ${compact(valueAt(h))}`);
  const evCount = tl.futurePoints.reduce((a, p) => a + (p.dayOffset > 0 ? p.events.filter((e) => e.type !== 'breach').length : 0), 0);
  $('eventCountSummary').textContent = tr(`${evCount} scheduled event${evCount === 1 ? '' : 's'}`);

  $$('.horizon-btn').forEach((b) => b.classList.toggle('active', Number(b.dataset.horizon) === us().horizonDays));
  $('ghostToggleBtn').classList.toggle('active', !!us().ghostEnabled);
  $('ghostToggleBtn').setAttribute('aria-pressed', String(!!us().ghostEnabled));
}

function renderStressOverlay(futPts, pal) {
  const { tl } = derived;
  const st = tl.stress;
  const nw = isNetWorth();
  const baseSeries = nw ? tl.baselineNetWorthCurve : tl.baselinePoints && tl.baselinePoints.map((p) => p.balance);
  const on = !!(st && st.active && st.peak && baseSeries);
  const ids = ['stressDeltaArea', 'baselineCurvePath', 'stressCurvePath'];
  if (!on) {
    ids.forEach((id) => { $(id).style.display = 'none'; });
    $('stressMarkerGroup').style.display = 'none';
    $('stressDeltaArea').setAttribute('points', '');
    return;
  }
  const stressedVals = nw ? tl.totalNetWorthCurve : tl.futurePoints.map((p) => p.balance);
  const baseVal = (i) => baseSeries[i];
  const stressed = [];
  const base = [];
  for (let i = 0; i <= tl.horizon; i++) {
    const x = xOf(i);
    stressed.push([x, yOf(stressedVals[i])]);
    base.push([x, yOf(baseVal(i))]);
  }
  $('baselineCurvePath').setAttribute('d', pathOf(base));
  $('baselineCurvePath').setAttribute('stroke', pal.ghost);
  $('stressCurvePath').setAttribute('d', pathOf(stressed));
  $('stressDeltaArea').setAttribute('points', stressed.concat(base.slice().reverse()).map((p) => `${f1(p[0])},${f1(p[1])}`).join(' '));
  ids.forEach((id) => { $(id).style.display = ''; });

  const pk = st.peak;
  const px = xOf(pk.dayOffset);
  const py = yOf(stressedVals[pk.dayOffset]);
  const grp = $('stressMarkerGroup');
  grp.style.display = '';
  $('stressPeakDot').setAttribute('cx', f1(px));
  $('stressPeakDot').setAttribute('cy', f1(py));
  $('stressPeakDot').setAttribute('stroke', pal.dotStroke);
  const drop = $('stressDropLine');
  drop.setAttribute('x1', f1(px));
  drop.setAttribute('x2', f1(px));
  drop.setAttribute('y1', f1(py));
  drop.setAttribute('y2', geo.y1);
  const badgeText = `${fmtStressPct(st.pct)} Stress test`;
  const bw = Math.max(64, badgeText.length * 5.4 + 14);
  const bx = clamp(px, geo.x0 + bw / 2, geo.x1 - bw / 2);
  const by = py > geo.y0 + 28 ? py - 26 : py + 12;
  $('stressBadgeRect').setAttribute('x', f1(bx - bw / 2));
  $('stressBadgeRect').setAttribute('y', f1(by));
  $('stressBadgeRect').setAttribute('width', f1(bw));
  $('stressBadgeText').setAttribute('x', f1(bx));
  $('stressBadgeText').setAttribute('y', f1(by + 11));
  $('stressBadgeText').textContent = tr(badgeText);
  const lbl = $('stressDropLabel');
  lbl.setAttribute('x', f1(clamp(px, geo.x0 + 20, geo.x1 - 20)));
  lbl.setAttribute('y', geo.y1 - 5);
  lbl.textContent = st.targetLabel;
}

function renderGoalPin() {
  const pal = getChartPalette();
  const pin = derived.tl.pin;
  const x = xOf(pin.dayOffset);
  const y = clamp(yOf(pin.targetBalance), geo.y0 - 4, geo.y1 + 4);
  ['targetPinHalo', 'targetPinKnob'].forEach((id) => {
    $(id).setAttribute('cx', f1(x));
    $(id).setAttribute('cy', f1(y));
  });
  $('targetPinHalo').setAttribute('r', 18);
  $('targetPinKnob').setAttribute('fill', pal.crosshair);
  $('targetPinKnob').setAttribute('stroke', pal.dotStroke);
  const badge = $('targetPinLockBadge');
  badge.setAttribute('x', f1(x));
  badge.setAttribute('y', f1(y - 14));
  badge.style.display = us().pinLocked ? '' : 'none';
  $('targetPinGroup').style.cursor = us().pinLocked ? 'default' : 'grab';
  $('chartStage').style.touchAction = us().pinLocked ? 'pan-y' : 'none';
}

function renderCallouts() {
  const { tl, pf } = derived;
  const pin = tl.pin;
  const date = formatShortDate(addDaysISO(tl.today, pin.dayOffset));
  const status = pin.gapToGoal > 0
    ? `trim ${compact(pin.dailyTrimNeeded)}/day`
    : `on track (+${compact(-pin.gapToGoal)})`;
  $('targetSolverText').textContent = tr(`🎯 ${compact(pin.targetBalance)} by ${date} • ${status}`);

  const activeHoldings = pf.holdings.filter((h) => h.units > 0);
  const bullish = activeHoldings.filter((h) => h.signal === 'UPTREND').length;
  const bearish = activeHoldings.filter((h) => h.signal === 'DOWNTREND').length;
  const pfRegime = bullish > bearish ? 'UPTREND' : bearish > bullish ? 'DOWNTREND' : 'MIXED';
  const unPct = pf.totalCostBasisIDR > 0 ? `${pctText(pf.totalUnrealizedPnLPct, 1)} unrealized` : compact(pf.totalValueIDR);
  $('timelinePortfolioStatusText').textContent = tr(activeHoldings.length
    ? `📈 Portfolio: ${pfRegime} (${bullish}/${activeHoldings.length} Bullish) • ${unPct}`
    : '📈 Portfolio: No open holdings yet');

  const locked = !!us().pinLocked;
  const lockBtn = $('togglePinLockBtn');
  lockBtn.classList.toggle('locked', locked);
  lockBtn.setAttribute('aria-pressed', String(locked));
  $('pinLockIcon').textContent = locked ? '🔒' : '🔓';
  $('pinLockLabel').textContent = tr(locked ? 'Pin Locked' : 'Pin Free');

  const breach = tl.breachPoint;
  const pill = $('breachWarningPill');
  if (breach) {
    pill.style.display = '';
    $('breachWarningText').textContent = tr(`Floor breach in ${breach.dayOffset}d (${formatShortDate(breach.date)})`);
  } else {
    pill.style.display = 'none';
  }

  renderStressControls();
}

function fmtStressPct(p) {
  const n = Math.round(p * 100) / 100;
  return `${n > 0 ? '+' : ''}${n}%`;
}

function renderStressControls() {
  const { tl } = derived;
  const st = tl.stress;
  const sel = $('stressTargetSelect');
  const subs = state.subscriptions;
  const wanted = ['all'].concat(subs.map((s) => s.id)).join('|');
  if (sel.dataset.sig !== wanted) {
    sel.innerHTML = '<option value="all">All Subscriptions</option>' + subs.map((s) => `<option value="${esc(s.id)}">${esc(s.name)}</option>`).join('');
    sel.dataset.sig = wanted;
  }
  const cur = currentStress();
  const tgt = cur.targetId && (cur.targetId === 'all' || subs.some((s) => s.id === cur.targetId)) ? cur.targetId : 'all';
  if (sel.value !== tgt) sel.value = tgt;
  const pct = Number(cur.pct) || 0;
  $('stressPctLabel').textContent = tr(pct === 0 ? '0% (Baseline)' : `${fmtStressPct(pct)} ${st.targetLabel || 'subscriptions'}`);
  if (document.activeElement !== $('stressSlider') && Number($('stressSlider').value) !== pct) $('stressSlider').value = pct;
  if (document.activeElement !== $('stressStartInput')) $('stressStartInput').value = st.startDate;
  if (document.activeElement !== $('stressEndInput')) $('stressEndInput').value = st.endDate;
}

/* ---- inspector / scrub ---------------------------------------------------- */

function updateScrub() {
  const off = ui.scrubOff !== null ? ui.scrubOff : ui.pinnedOff;
  const group = $('scrubGroup');
  if (ui.scrubOff !== null || ui.pinnedOff !== null) {
    const pal = getChartPalette();
    const o = off;
    const x = xOf(o);
    const y = yOf(valueAt(o));
    group.style.display = '';
    const cross = $('scrubCrosshair');
    cross.setAttribute('x1', f1(x));
    cross.setAttribute('x2', f1(x));
    cross.setAttribute('y1', geo.y0);
    cross.setAttribute('y2', geo.y1);
    cross.setAttribute('stroke', pal.crosshair);
    $('scrubHalo').setAttribute('fill', pal.crosshair);
    $('scrubDot').setAttribute('fill', pal.crosshair);
    $('scrubDot').setAttribute('stroke', pal.dotStroke);
    ['scrubHalo', 'scrubDot'].forEach((id) => {
      $(id).setAttribute('cx', f1(x));
      $(id).setAttribute('cy', f1(y));
    });
  } else {
    group.style.display = 'none';
  }
  renderInspector(off);
}

function eventChipClass(type) {
  if (type === 'income') return 'income';
  if (type === 'wish') return 'wish';
  if (type === 'sub') return 'sub';
  return 'expense';
}

function renderInspector(off) {
  const { tl } = derived;
  const card = $('inspectorCard');
  if (off === null || off === undefined) {
    card.classList.remove('active');
    $('inspectorIdleHint').style.display = '';
    $('inspectorActiveContent').style.display = 'none';
    $('idlePaceBadge').textContent = `−${compact(tl.routineDailyBurn)}/day`;
    return;
  }
  card.classList.add('active');
  $('inspectorIdleHint').style.display = 'none';
  $('inspectorActiveContent').style.display = 'flex';

  const iso = addDaysISO(tl.today, off);
  $('scrubDateLabel').textContent = tr(off === 0 ? `Today • ${formatShortDate(iso)}` : `${formatShortDate(iso)} • ${off > 0 ? '+' : ''}${off}d`);
  $('pinnedBadge').style.display = ui.pinnedOff !== null && ui.scrubOff === null ? '' : 'none';

  const v = valueAt(off);
  $('scrubBalanceLabel').textContent = isNetWorth() && off >= 0 ? `${tr('Net Worth')} ${money(v)}` : money(v);

  const pt = off < 0 ? tl.pastPoints[off + PAST_DAYS] : tl.futurePoints[off];
  $('scrubRateLabel').textContent = tr(off > 0
    ? `Pace: −${money(tl.routineDailyBurn)}/day`
    : `Net: ${signedMoney(pt ? pt.netDayDelta : 0)}`);
  $('scrubDeltaToday').textContent = tr(`${signedMoney(v - valueAt(0))} vs today`);

  let sub = '';
  if (off >= 0 && isNetWorth()) {
    const inv = tl.investedExpectedCurve[off];
    const halfBand = Math.round(((tl.investedUpper1Sigma[off] || inv) - (tl.investedLower1Sigma[off] || inv)) / 2);
    sub = `Liquid ${compact(liquidAt(off))} • Invested ${compact(inv)} (±${compact(halfBand)})`;
  } else if (off >= 0 && us().ghostEnabled) {
    const gp = tl.ghostPoints[off];
    if (gp) sub = `${signedMoney(liquidAt(off) - gp.balance)} vs prior month`;
  }
  $('scrubDeltaGhost').textContent = sub;

  const events = pt ? pt.events : [];
  const chips = [];
  for (const e of events) {
    chips.push(`<span class="event-chip ${eventChipClass(e.type)}">${esc(e.label)} ${esc(signedCompact(e.amount))}</span>`);
  }
  if (off > 0) chips.push(`<span class="event-chip pace">Routine −${esc(compact(tl.routineDailyBurn))}</span>`);
  if (!chips.length) chips.push('<span class="event-chip pace">No events</span>');
  const shown = chips.slice(0, 3);
  if (chips.length > 3) shown.push(`<span class="event-chip pace">+${chips.length - 3} more</span>`);
  $('scrubEventsList').innerHTML = shown.join('');
}

/* ---- chart gestures --------------------------------------------------------- */

const gesture = { active: false, mode: '', pointerId: null, startX: 0, startY: 0, moved: 0 };

function svgPoint(e) {
  const rect = $('chartStage').getBoundingClientRect();
  const w = rect.width || geo.W;
  const h = rect.height || geo.H;
  return { x: ((e.clientX - rect.left) * geo.W) / w, y: ((e.clientY - rect.top) * geo.H) / h };
}

function nearestDotOff(pt, radius = 14) {
  let best = null;
  let bestD = radius;
  for (const d of geo.dots) {
    const dist = Math.hypot(d.x - pt.x, d.y - pt.y);
    if (dist <= bestD) { bestD = dist; best = d.off; }
  }
  return best;
}

function setScrub(off) {
  ui.scrubOff = off;
  schedule('scrub', updateScrub);
}

function previewPin(pt) {
  const h = geo.h;
  const day = clamp(offOfX(pt.x), Math.min(3, h), h);
  const target = Math.max(0, Math.round(valOfY(clamp(pt.y, geo.y0, geo.y1)) / 50000) * 50000);
  preview.targetGoal = { dayOffset: day, targetBalance: target };
  schedule('timeline', () => { recompute(); renderChart(); });
}

function bindChart() {
  const stage = $('chartStage');

  stage.addEventListener('pointerdown', (e) => {
    const pt = svgPoint(e);
    gesture.active = true;
    gesture.pointerId = e.pointerId;
    gesture.startX = pt.x;
    gesture.startY = pt.y;
    gesture.moved = 0;
    const onPin = !!(e.target && e.target.closest && e.target.closest('#targetPinGroup'));
    if (onPin && !us().pinLocked) {
      gesture.mode = 'pin';
      $('targetPinGroup').style.cursor = 'grabbing';
    } else {
      gesture.mode = 'scrub';
      if (onPin && us().pinLocked) toast('Goal Pin is locked — tap 🔒 Pin Locked to move it', null, 2600);
      setScrub(offOfX(pt.x));
    }
    try { stage.setPointerCapture(e.pointerId); } catch (err) { /* ignore */ }
  });

  stage.addEventListener('pointermove', (e) => {
    const pt = svgPoint(e);
    if (!gesture.active) {
      if (e.pointerType === 'mouse') setScrub(offOfX(pt.x)); // hover scrub
      return;
    }
    if (e.pointerId !== gesture.pointerId) return;
    gesture.moved = Math.max(gesture.moved, Math.hypot(pt.x - gesture.startX, pt.y - gesture.startY));
    if (gesture.mode === 'pin') previewPin(pt);
    else setScrub(offOfX(pt.x));
  });

  const finish = (e, cancelled) => {
    if (!gesture.active || e.pointerId !== gesture.pointerId) return;
    const pt = svgPoint(e);
    const mode = gesture.mode;
    const tap = gesture.moved < 6 && !cancelled;
    gesture.active = false;
    gesture.mode = '';
    try { stage.releasePointerCapture(e.pointerId); } catch (err) { /* ignore */ }

    if (mode === 'pin') {
      if (preview.targetGoal && !cancelled) {
        const next = { ...preview.targetGoal };
        preview.targetGoal = undefined;
        commit('Goal Pin moved', () => {
          us().targetGoal = next;
          const needed = [30, 60, 90].find((x) => x >= next.dayOffset) || 90;
          if (needed > us().horizonDays) us().horizonDays = needed;
        });
      } else {
        preview.targetGoal = undefined;
        recompute();
        renderChart();
      }
      return;
    }

    if (tap) {
      const off = nearestDotOff(pt, 16) !== null ? nearestDotOff(pt, 16) : offOfX(pt.x);
      ui.pinnedOff = ui.pinnedOff === off ? null : off;
    }
    // touch / pen: scrub ends on release; mouse keeps hover until it leaves
    if (e.pointerType !== 'mouse') ui.scrubOff = null;
    schedule('scrub', updateScrub);
  };

  stage.addEventListener('pointerup', (e) => finish(e, false));
  stage.addEventListener('pointercancel', (e) => finish(e, true));
  stage.addEventListener('pointerleave', (e) => {
    if (e.pointerType === 'mouse' && !gesture.active) setScrub(null);
  });

  $('pinnedBadge').addEventListener('click', (e) => {
    e.stopPropagation();
    ui.pinnedOff = null;
    updateScrub();
  });

  /* responsive viewBox: always 1 SVG unit = 1 CSS px horizontally */
  const applySize = () => {
    const W = Math.max(300, Math.round(stage.clientWidth));
    if (W === geo.W && $('timelineSvg').getAttribute('viewBox') === `0 0 ${W} ${CHART_H}`) return;
    geo.W = W;
    $('timelineSvg').setAttribute('viewBox', `0 0 ${W} ${CHART_H}`);
    if (derived) renderChart();
  };
  if (typeof ResizeObserver !== 'undefined') {
    let queued = false;
    new ResizeObserver(() => {
      if (queued) return;
      queued = true;
      requestAnimationFrame(() => { queued = false; applySize(); });
    }).observe(stage);
  } else {
    window.addEventListener('resize', applySize);
  }
  applySize();
}

/* ========================================================================== */
/* RENDER: logger, rhythm, activity, insights                                  */
/* ========================================================================== */

function updateLoggerPreview() {
  const raw = $('loggerAmountInput').value;
  const amt = parseAmt(raw);
  const badge = $('amountEvalBadge');
  const isPlain = /^\s*[\d.,]+\s*$/.test(raw);
  if (amt > 0 && !isPlain) {
    badge.style.display = '';
    badge.textContent = `= ${money(amt)}`;
  } else {
    badge.style.display = 'none';
  }

  const isIncome = ui.txType === 'income';
  const wage = us().hourlyWage;
  $('workHoursVal').textContent = isIncome || !wage ? '—' : `${(amt / wage).toFixed(1)} hrs`;

  let impact = 'none';
  if (amt > 0 && derived) {
    const pin = derived.tl.pin;
    const gapNow = pin.gapToGoal;
    const gapNext = gapNow + (isIncome ? -amt : amt);
    const trimNow = gapNow > 0 ? Math.ceil(gapNow / pin.dayOffset) : 0;
    const trimNext = gapNext > 0 ? Math.ceil(gapNext / pin.dayOffset) : 0;
    const diff = trimNext - trimNow;
    impact = diff === 0 ? 'none' : `${diff > 0 ? '+' : '−'}${compact(Math.abs(diff))}/day trim`;
  }
  $('goalShiftPreview').textContent = tr(`Goal impact: ${impact}`);

  const btn = $('commitLogBtn');
  btn.textContent = tr(isIncome ? 'Log Income & Lift Timeline' : 'Log Expense & Bend Timeline');
  btn.disabled = !(amt > 0);

  $('typeExpenseBtn').classList.toggle('active', !isIncome);
  $('typeIncomeBtn').classList.toggle('active', isIncome);
  $('typeExpenseBtn').setAttribute('aria-pressed', String(!isIncome));
  $('typeIncomeBtn').setAttribute('aria-pressed', String(isIncome));
  $('loggerCategorySelect').style.display = isIncome ? 'none' : '';

  const iso = ui.txDateISO || todayISO();
  const off = diffDaysISO(todayISO(), iso);
  $('quickDatePillBtn').textContent = tr((off === 0 ? 'Today' : off === -1 ? 'Yesterday' : formatShortDate(iso)) + ' ▾');
  $$('#datePickerDrawer [data-day-offset]').forEach((b) => b.classList.toggle('active', Number(b.dataset.dayOffset) === off));
}

function renderHabitChips() {
  const host = $('customHabitChips');
  host.innerHTML = us().customHabits.map((h) =>
    `<button type="button" class="habit-chip" data-custom-habit="${esc(h.id)}" data-title="${esc(h.label)}" data-amt="${h.amount}" data-cat="${esc(h.category)}" data-type="${esc(h.type)}">${esc(h.label)} ${esc(compact(h.amount))}<span class="chip-x" data-del-habit="${esc(h.id)}" role="button" aria-label="Remove ${esc(h.label)}">×</span></button>`
  ).join('');
}

function expenseByDate() {
  const map = {};
  for (const t of state.transactions) {
    if (t.type === 'expense') map[t.date] = (map[t.date] || 0) + t.amount;
  }
  return map;
}

function weekStatus() {
  const today = todayISO();
  const mIdx = dayOfWeekMondayFirst(today);
  const byDate = expenseByDate();
  const claimed = new Set(us().noSpendDates);
  const burn = derived ? derived.tl.routineDailyBurn : 0;
  const days = [];
  for (let i = 0; i < 7; i++) {
    const iso = addDaysISO(today, i - mIdx);
    const spent = byDate[iso] || 0;
    let status;
    if (iso > today) status = 'future';
    else if (spent > 0) status = burn > 0 && spent > burn ? 'over' : 'spent';
    else if (iso < today || claimed.has(iso)) status = 'nospend';
    else status = 'open';
    days.push({ i, iso, spent, status, isToday: iso === today });
  }
  return days;
}

function renderRhythm() {
  const days = weekStatus();
  const buttons = $$('#rhythmStrip .rhythm-day');
  days.forEach((d) => {
    const b = buttons[d.i];
    if (!b) return;
    b.className = 'rhythm-day' + (d.status !== 'open' ? ` ${d.status}` : '') + (d.isToday ? ' today' : '');
    b.dataset.iso = d.iso;
  });
  const free = days.filter((d) => d.status === 'nospend').length;
  const q = us().dailyCapConfig.weeklyNoSpendTarget;
  $('rhythmSummary').textContent = tr(`${free} of 7 days spend-free${q ? ` • goal ${q}/week` : ''}`);

  const todayInfo = days.find((d) => d.isToday);
  const claimedToday = us().noSpendDates.includes(todayISO());
  const btn = $('claimNoSpendBtn');
  btn.disabled = !todayInfo || todayInfo.spent > 0 || claimedToday;
  btn.textContent = tr(claimedToday ? '✅ Claimed today' : '✨ Claim No-Spend Day');
}

function actIcon(tx) {
  const t = String(tx.title).toLowerCase();
  if (tx.type === 'income') return /salary|gaji|payday|income/.test(t) ? '💼' : '💸';
  if (/matcha|coffee|kopi|boba|tea/.test(t)) return '☕';
  if (/lunch|dinner|brunch|food|makan|meal|groc/.test(t)) return '🍱';
  if (/ride|commute|fuel|grab|gojek|transport|bensin/.test(t)) return '🛵';
  if (/electric|listrik|internet|wifi|token|utilit|kost|rent/.test(t)) return '💡';
  if (/pharm|vitamin|doctor|medic|apotek/.test(t)) return '💊';
  if (/game|top-up|stream/.test(t)) return '🎮';
  return tx.category === 'Needs' ? '🧾' : '✨';
}

function renderActivity() {
  $$('#activityFilterPills .filter-pill').forEach((b) => b.classList.toggle('active', b.dataset.filter === ui.filter));
  const sorted = state.transactions
    .map((t, i) => ({ t, i }))
    .sort((a, b) => (a.t.date === b.t.date ? b.i - a.i : a.t.date < b.t.date ? 1 : -1))
    .map((x) => x.t)
    .filter((t) => ui.filter === 'All' || t.category === ui.filter);

  const host = $('activityListContainer');
  if (!sorted.length) {
    host.innerHTML = `<div class="empty-state">${esc(tr('Nothing here yet — log your first entry above.'))}</div>`;
    return;
  }
  const visible = sorted.slice(0, ui.activityLimit);
  let html = visible.map((t) => {
    const income = t.type === 'income';
    const cat = income ? 'Income' : t.category;
    const tint = income ? 'income' : cat === 'Wants' ? 'wants' : 'needs';
    const vc = !income && cat === 'Wants'
      ? `<div class="value-check-row"><span>Was it worth it?</span><div class="vc-btns">
          <button type="button" class="vc-btn${t.valueTag === 'worth' ? ' selected-worth' : ''}" data-vc="worth" data-id="${esc(t.id)}">Worth it</button>
          <button type="button" class="vc-btn${t.valueTag === 'neutral' ? ' selected-neutral' : ''}" data-vc="neutral" data-id="${esc(t.id)}">Meh</button>
          <button type="button" class="vc-btn${t.valueTag === 'skip' ? ' selected-skip' : ''}" data-vc="skip" data-id="${esc(t.id)}">Regret</button>
        </div></div>`
      : '';
    return `<div class="list-item" data-tx="${esc(t.id)}">
      <div class="list-item-main">
        <div class="act-row"><span class="act-ico ${tint}" aria-hidden="true">${actIcon(t)}</span>
          <div><div class="item-title">${esc(t.title)}</div>
          <div class="item-sub"><span class="cat-tag ${esc(cat)}">${esc(tr(cat))}</span><span>${esc(formatShortDate(t.date))}</span></div></div></div>
        <div class="tabular act-amt ${income ? 'income' : 'expense'}">${income ? '+' : '−'}${esc(money(t.amount))}</div>
      </div>${vc}</div>`;
  }).join('');
  if (sorted.length > visible.length) {
    html += `<button type="button" class="pill-btn load-more" id="loadMoreActivityBtn">Show ${Math.min(ACTIVITY_PAGE, sorted.length - visible.length)} more</button>`;
  }
  host.innerHTML = html;
}

function renderInsights() {
  const { tele } = derived;
  $('teleDailyBurn').textContent = money(tele.dailyBurn);
  $('teleHabitCost').textContent = money(tele.habit90DayCost);
  $('teleSplitDrift').textContent = `${tele.splitDriftPct > 0 ? '+' : ''}${tele.splitDriftPct.toFixed(1)} pts`;
  $('teleRunway').textContent = tr(tele.runwayDays >= 999 ? '999+ days' : `${tele.runwayDays} days`);
  $('teleImpulse').textContent = `${tele.impulseShockRatioPct.toFixed(1)}%`;
  $('teleCalendarLoss').textContent = tr(`${money(tele.monthlyCalendarDailyLoss)}/day`);
}

/* ========================================================================== */
/* RENDER: invest & lab                                                        */
/* ========================================================================== */

const pnlClass = (v) => (v > 0 ? 'pos' : v < 0 ? 'neg' : '');

/** Locale-aware quantity: EN 1,234.5 / ID 1.234,5; up to 6 decimals (8 for crypto), trailing zeros trimmed. */
function fmtQtyNumber(q, maxDp) {
  return Number(q).toLocaleString(LANG === 'id' ? 'id-ID' : 'en-US', { minimumFractionDigits: 0, maximumFractionDigits: maxDp });
}
const fmtUnits = (units, assetType) => fmtQtyNumber(unitsToQty(units, assetType), unitDecimals(assetType));
const shareWord = () => (LANG === 'id' ? 'lbr' : 'sh');

function unitsLabel(h) {
  const qty = fmtUnits(h.units, h.assetType);
  if (h.assetType === 'CRYPTO') return `${qty} ${h.ticker}`;
  if (h.assetType === 'IDX') return `${qty} ${shareWord()} (${fmtQtyNumber(unitsToQty(h.units, 'IDX') / 100, 6)} lot)`;
  return `${qty} ${shareWord()}`;
}

function diagnosticsText(ticker) {
  const e = market[ticker];
  if (!e) return 'No price history for this ticker yet.';
  const d = e.diagnostics;
  const meaning = {
    UPTREND: 'Signal UPTREND: the damped trend is positive, EMA7 is above EMA21 and volatility is calm.',
    DOWNTREND: 'Signal DOWNTREND: the damped trend is negative, EMA7 is below EMA21 and volatility is calm.',
    HOLD: 'Signal HOLD: trend and EMAs disagree, volatility is elevated, or there is too little history.',
  }[e.signal] || '';
  return `Holt trend (annualised): ${pctText(d.holtAnnualizedPct)}\nEMA7 vs EMA21: ${pctText(d.ema7vs21Pct, 2)}\nVolatility ratio (20d / 250d): ${d.volRatio.toFixed(2)}×\n${meaning}`;
}

function renderInvest() {
  const { pf } = derived;
  $('pfTotalValue').textContent = money(pf.totalValueIDR);
  const un = $('pfUnrealized');
  un.textContent = signedMoney(pf.totalUnrealizedPnLIDR);
  un.className = `tabular pf-stat-val ${pnlClass(pf.totalUnrealizedPnLIDR)}`;
  $('pfUnrealizedPct').textContent = pf.totalCostBasisIDR > 0 ? pctText(pf.totalUnrealizedPnLPct, 2) : '';
  const re = $('pfRealized');
  re.textContent = signedMoney(pf.totalRealizedPnLIDR);
  re.className = `tabular pf-stat-val ${pnlClass(pf.totalRealizedPnLIDR)}`;
  $('pfCostBasis').textContent = `Cost basis ${compact(pf.totalCostBasisIDR)}`;

  /* workbench */
  const cfg = previewCfg || us().predictorConfig;
  $('valResponsiveness').textContent = cfg.responsiveness.toFixed(2);
  $('valHorizonBias').textContent = cfg.horizonBias.toFixed(2);
  $('valTurbulence').textContent = cfg.turbulenceFilter.toFixed(2);
  if (!previewCfg) {
    $('sliderResponsiveness').value = cfg.responsiveness;
    $('sliderHorizonBias').value = cfg.horizonBias;
    $('sliderTurbulence').value = cfg.turbulenceFilter;
  }
  $$('#modelPresetPills [data-preset]').forEach((b) => {
    const p = MODEL_PRESETS[b.dataset.preset];
    const match = p
      && Math.abs(p.responsiveness - cfg.responsiveness) < 0.005
      && Math.abs(p.horizonBias - cfg.horizonBias) < 0.005
      && Math.abs(p.turbulenceFilter - cfg.turbulenceFilter) < 0.01;
    b.classList.toggle('active', !!match);
  });

  const n = pf.holdings.length;
  const empty = n === 0;
  $('investEmptyCard').style.display = empty ? '' : 'none';
  ['techTerminalCard', 'relativeRaceCard', 'backtestCard'].forEach((id) => { $(id).style.display = empty ? 'none' : ''; });
  $('investEmptyText').textContent = tr('Add your first asset to unlock the technical terminal, return race and forecasts.');
  $('workbenchHint').textContent = empty
    ? tr('Add an asset to see the model at work.')
    : (LANG === 'id' ? `Atur prakiraan tren teredam. Perubahan dihitung ulang untuk ${n} aset.` : `Tune the damped-trend forecast. Changes re-run all ${n} asset${n === 1 ? '' : 's'}.`);

  if (!empty) renderTechTerminal();
  if (!empty) renderRelativeRace();
  renderBacktest();
  renderAllocationDriftBar();
  renderHoldings();
  renderTradePreview();
}

function entryClosesIDR(entry) {
  if (!entry) return [];
  const mult = entry.nativeCurrency === 'USD' ? fxr() : 1;
  if (Array.isArray(entry.dailyCloses) && entry.dailyCloses.length) {
    return entry.dailyCloses
      .map((r) => ({ date: r.date, close: Math.round(Number(r.close) * mult) }))
      .filter((r) => Number.isFinite(r.close) && r.close > 0);
  }
  if (entry.latestPriceIDR > 0) return [{ date: entry.lastUpdatedDate || todayISO(), close: entry.latestPriceIDR }];
  return [];
}

function regimeColor(signal, pal) {
  if (signal === 'UPTREND') return pal.emerald;
  if (signal === 'DOWNTREND') return pal.coral;
  return pal.amber;
}

function renderTechTerminal() {
  const m = previewMarket || market;
  const cfg = previewCfg || us().predictorConfig;
  const pal = getChartPalette();
  const tickers = [...new Set(pfTickers())].filter((t) => m[t]);
  if (!tickers.length) return;

  if (!ui.techTicker || !tickers.includes(ui.techTicker)) {
    const topHolding = derived.pf.holdings.find((h) => h.units > 0 && m[h.ticker]);
    ui.techTicker = topHolding ? topHolding.ticker : tickers[0];
  }

  $('techTickerPills').innerHTML = tickers.map((t) =>
    `<button type="button" class="pill-btn small${t === ui.techTicker ? ' active' : ''}" data-tech-ticker="${esc(t)}">${esc(t)}</button>`
  ).join('');
  $$('#techTimeframePills [data-tf]').forEach((b) => b.classList.toggle('active', Number(b.dataset.tf) === ui.techTf));

  const entry = m[ui.techTicker];
  const holding = derived.pf.holdings.find((h) => h.ticker === ui.techTicker);
  const fullCloses = entryClosesIDR(entry);
  const series = computeTechnicalSeries(fullCloses, cfg);
  const n = series.closesIDR.length;
  const win = Math.min(n, ui.techTf);
  const start = Math.max(0, n - win);

  const histCloses = series.closesIDR.slice(start);
  const histEma7 = series.ema7.slice(start);
  const histEma21 = series.ema21.slice(start);
  const histVol = series.rollingVol20.slice(start);
  const histDates = series.dates.slice(start);

  const sig = entry.signal || series.signal || 'HOLD';
  const badge = $('techRegimeBadge');
  badge.textContent = tr(sig);
  badge.className = `signal-badge ${sig.toLowerCase()}`;

  const lastIdx = Math.max(0, histCloses.length - 1);
  const lastPrice = histCloses[lastIdx] || entry.latestPriceIDR || 0;
  const e7 = histEma7[lastIdx] || lastPrice;
  const e21 = histEma21[lastIdx] || lastPrice;
  const emaGapPct = e21 > 0 ? ((e7 / e21 - 1) * 100) : 0;
  $('techEmaSpread').textContent = tr(`${emaGapPct >= 0 ? '+' : ''}${emaGapPct.toFixed(2)}% ${emaGapPct >= 0 ? 'bullish' : 'bearish'} cross`);

  const avgCost = holding && holding.units > 0 ? holding.avgBuyPriceIDR : 0;
  const f30Mult = series.forecast90d[30] ? series.forecast90d[30].expectedMult : 1;
  const f30Price = Math.round(lastPrice * f30Mult);

  const scrubIdx = ui.techScrubIdx !== null ? clamp(ui.techScrubIdx, 0, lastIdx) : lastIdx;
  const sPrice = histCloses[scrubIdx] || lastPrice;
  const sE7 = histEma7[scrubIdx] || sPrice;
  const sE21 = histEma21[scrubIdx] || sPrice;
  $('techReadPrice').textContent = compact(sPrice);
  $('techReadVsCost').textContent = avgCost > 0 ? pctText(((sPrice / avgCost) - 1) * 100, 1) : '—';
  $('techReadEma').textContent = `${compact(sE7)} / ${compact(sE21)}`;
  $('techReadForecast').textContent = `${compact(f30Price)} (${pctText((f30Mult - 1) * 100, 1)})`;

  /* ---- Upper Price + EMA + Cost + 90D Forecast SVG ---- */
  const W = 380;
  const H = 180;
  const padL = 46;
  const padR = 12;
  const padT = 14;
  const padB = 22;
  const forecastDays = 90;
  const totalSlots = Math.max(2, histCloses.length + forecastDays);
  const xAt = (idx) => padL + (idx / Math.max(1, totalSlots - 1)) * (W - padL - padR);

  const fExp = [];
  const fUp = [];
  const fLo = [];
  for (let d = 0; d <= forecastDays; d++) {
    const pt = series.forecast90d[d] || { expectedMult: 1, upper1SigmaMult: 1, lower1SigmaMult: 1 };
    fExp.push(lastPrice * pt.expectedMult);
    fUp.push(lastPrice * pt.upper1SigmaMult);
    fLo.push(lastPrice * pt.lower1SigmaMult);
  }

  let lo = Infinity;
  let hi = -Infinity;
  const take = (v) => { if (Number.isFinite(v) && v > 0) { lo = Math.min(lo, v); hi = Math.max(hi, v); } };
  histCloses.forEach(take);
  histEma7.forEach(take);
  histEma21.forEach(take);
  fUp.forEach(take);
  fLo.forEach(take);
  if (avgCost > 0) take(avgCost);
  if (!Number.isFinite(lo)) { lo = 0; hi = 1; }
  const span = hi - lo;
  const yPad = span > 0 ? span * 0.08 : Math.max(1, hi * 0.05);
  const dMin = lo - yPad;
  const dMax = hi + yPad;
  const yAt = (v) => H - padB - ((v - dMin) / (dMax - dMin)) * (H - padT - padB);

  const regColor = regimeColor(sig, pal);
  const pricePts = histCloses.map((v, i) => [xAt(i), yAt(v)]);
  const ema7Pts = histEma7.map((v, i) => [xAt(i), yAt(v)]);
  const ema21Pts = histEma21.map((v, i) => [xAt(i), yAt(v)]);
  const todayIdx = Math.max(0, histCloses.length - 1);
  const fExpPts = fExp.map((v, d) => [xAt(todayIdx + d), yAt(v)]);
  const fUpPts = fUp.map((v, d) => [xAt(todayIdx + d), yAt(v)]);
  const fLoPts = fLo.map((v, d) => [xAt(todayIdx + d), yAt(v)]);

  let svg = `<defs><linearGradient id="techAreaGrad" x1="0" y1="0" x2="0" y2="1"><stop offset="0%" stop-color="${regColor}" stop-opacity="0.26"/><stop offset="100%" stop-color="${regColor}" stop-opacity="0.0"/></linearGradient></defs>`;
  for (let i = 0; i <= 3; i++) {
    const v = dMin + ((dMax - dMin) * i) / 3;
    const y = yAt(v);
    svg += `<line x1="${padL}" x2="${W - padR}" y1="${f1(y)}" y2="${f1(y)}" stroke="${pal.grid}" stroke-width="1"/>`;
    svg += `<text x="${padL - 5}" y="${f1(y + 3)}" text-anchor="end" fill="${pal.axisText}" font-family="Space Grotesk, sans-serif" font-size="9" font-weight="600">${esc(compact(v))}</text>`;
  }

  const conePoly = fUpPts.concat(fLoPts.slice().reverse()).map((p) => `${f1(p[0])},${f1(p[1])}`).join(' ');
  svg += `<polygon points="${conePoly}" fill="${regColor}" opacity="0.14"/>`;

  if (pricePts.length > 1) {
    const base = H - padB;
    svg += `<path d="${pathOf(pricePts)} L${f1(pricePts[pricePts.length - 1][0])} ${base} L${f1(pricePts[0][0])} ${base} Z" fill="url(#techAreaGrad)"/>`;
    svg += `<path d="${pathOf(ema21Pts)}" fill="none" stroke="${pal.amber}" stroke-width="1.5" stroke-dasharray="4 3" opacity="0.9"/>`;
    svg += `<path d="${pathOf(ema7Pts)}" fill="none" stroke="${pal.cyan}" stroke-width="1.6" opacity="0.95"/>`;
    svg += `<path d="${pathOf(pricePts)}" fill="none" stroke="${regColor}" stroke-width="2.3" stroke-linecap="round" stroke-linejoin="round"/>`;
  }
  svg += `<path d="${pathOf(fExpPts)}" fill="none" stroke="${regColor}" stroke-width="2" stroke-dasharray="4 4" stroke-linecap="round"/>`;

  if (avgCost > 0) {
    const cy = yAt(avgCost);
    svg += `<line x1="${padL}" x2="${W - padR}" y1="${f1(cy)}" y2="${f1(cy)}" stroke="${pal.emerald}" stroke-width="1.2" stroke-dasharray="3 3" opacity="0.85"/>`;
    svg += `<text x="${W - padR}" y="${f1(cy - 4)}" text-anchor="end" fill="${pal.emerald}" font-family="Space Grotesk, sans-serif" font-size="8.5" font-weight="700">COST ${esc(compact(avgCost))}</text>`;
  }

  const tx = xAt(todayIdx);
  svg += `<line x1="${f1(tx)}" x2="${f1(tx)}" y1="${padT}" y2="${H - padB}" stroke="${pal.todayLine}" stroke-width="1.2" stroke-dasharray="2 3"/>`;
  svg += `<text x="${f1(padL)}" y="${H - 5}" text-anchor="start" fill="${pal.axisText}" font-family="Space Grotesk, sans-serif" font-size="9" font-weight="600">${esc(formatShortDate(histDates[0] || todayISO()))}</text>`;
  svg += `<text x="${f1(tx)}" y="${H - 5}" text-anchor="middle" fill="${pal.axisText}" font-family="Space Grotesk, sans-serif" font-size="9" font-weight="600">Today</text>`;
  svg += `<text x="${W - padR}" y="${H - 5}" text-anchor="end" fill="${pal.axisText}" font-family="Space Grotesk, sans-serif" font-size="9" font-weight="600">+90D</text>`;

  if (ui.techScrubIdx !== null && pricePts[scrubIdx]) {
    const sx = pricePts[scrubIdx][0];
    const sy = pricePts[scrubIdx][1];
    svg += `<line x1="${f1(sx)}" x2="${f1(sx)}" y1="${padT}" y2="${H - padB}" stroke="${pal.crosshair}" stroke-width="1.1" stroke-dasharray="3 3"/>`;
    svg += `<circle cx="${f1(sx)}" cy="${f1(sy)}" r="4.5" fill="${pal.crosshair}" stroke="${pal.dotStroke}" stroke-width="1.8"/>`;
  }
  $('techPriceSvg').innerHTML = svg;

  /* ---- Lower Volatility & Turbulence Gate Sub-Pane SVG ---- */
  const VH = 76;
  const vPadT = 8;
  const vPadB = 12;
  const vThresh = series.volThreshold;
  let vMax = vThresh * 1.25;
  histVol.forEach((v) => { if (Number.isFinite(v)) vMax = Math.max(vMax, v * 1.15); });
  if (!(vMax > 0)) vMax = 0.05;
  const vyAt = (v) => VH - vPadB - (v / vMax) * (VH - vPadT - vPadB);

  const volPts = histVol.map((v, i) => [xAt(i), vyAt(v)]);
  const thY = vyAt(vThresh);
  const curVol = histVol[lastIdx] || 0;
  const calm = curVol <= vThresh + 1e-12;
  $('techVolStatus').textContent = tr(`σ20 ${(curVol * 100).toFixed(2)}% vs Gate ${(vThresh * 100).toFixed(2)}% • ${calm ? 'CALM' : 'TURBULENT'}`);

  let vSvg = `<line x1="${padL}" x2="${W - padR}" y1="${f1(thY)}" y2="${f1(thY)}" stroke="${pal.coral}" stroke-width="1.3" stroke-dasharray="4 3"/>`;
  vSvg += `<text x="${padL - 5}" y="${f1(thY + 3)}" text-anchor="end" fill="${pal.coral}" font-family="Space Grotesk, sans-serif" font-size="8.5" font-weight="700">${(vThresh * 100).toFixed(1)}%</text>`;
  if (volPts.length > 1) {
    const vBase = VH - vPadB;
    vSvg += `<path d="${pathOf(volPts)} L${f1(volPts[volPts.length - 1][0])} ${vBase} L${f1(volPts[0][0])} ${vBase} Z" fill="${calm ? pal.cyan : pal.coral}" opacity="0.20"/>`;
    vSvg += `<path d="${pathOf(volPts)}" fill="none" stroke="${calm ? pal.cyan : pal.coral}" stroke-width="1.8" stroke-linecap="round"/>`;
  }
  vSvg += `<line x1="${f1(tx)}" x2="${f1(tx)}" y1="${vPadT}" y2="${VH - vPadB}" stroke="${pal.todayLine}" stroke-width="1" stroke-dasharray="2 3"/>`;
  if (ui.techScrubIdx !== null && volPts[scrubIdx]) {
    vSvg += `<line x1="${f1(volPts[scrubIdx][0])}" x2="${f1(volPts[scrubIdx][0])}" y1="${vPadT}" y2="${VH - vPadB}" stroke="${pal.crosshair}" stroke-width="1" stroke-dasharray="3 3"/>`;
  }
  $('techVolSvg').innerHTML = vSvg;
}

function renderRelativeRace() {
  const m = previewMarket || market;
  const pal = getChartPalette();
  $$('#raceTimeframePills [data-rtf]').forEach((b) => b.classList.toggle('active', Number(b.dataset.rtf) === ui.raceTf));

  const tickers = [...new Set(pfTickers())].filter((t) => m[t]);
  const lines = [];
  let minPct = 0;
  let maxPct = 0;

  tickers.forEach((ticker, idx) => {
    const closes = entryClosesIDR(m[ticker]);
    if (closes.length < 2) return;
    const slice = closes.slice(-Math.min(closes.length, ui.raceTf));
    const base = slice[0].close;
    if (!(base > 0)) return;
    const rets = slice.map((r) => ((r.close / base) - 1) * 100);
    rets.forEach((v) => { minPct = Math.min(minPct, v); maxPct = Math.max(maxPct, v); });
    lines.push({
      ticker,
      color: RACE_COLORS[idx % RACE_COLORS.length],
      rets,
      dates: slice.map((r) => r.date),
      latest: rets[rets.length - 1],
    });
  });

  lines.sort((a, b) => b.latest - a.latest);
  $('raceLegendChips').innerHTML = lines.map((l) => {
    const val = ui.raceScrubIdx !== null && l.rets[Math.min(ui.raceScrubIdx, l.rets.length - 1)] !== undefined
      ? l.rets[Math.min(ui.raceScrubIdx, l.rets.length - 1)]
      : l.latest;
    return `<span class="race-chip"><span class="race-dot" style="background:${l.color}"></span>${esc(l.ticker)} <span class="${val >= 0 ? 'pos' : 'neg'}">${pctText(val, 1)}</span></span>`;
  }).join('');

  if (!lines.length) {
    $('relativeRaceSvg').innerHTML = '';
    return;
  }

  const W = 380;
  const H = 165;
  const padL = 44;
  const padR = 12;
  const padT = 12;
  const padB = 20;
  const span = maxPct - minPct;
  const pad = span > 0 ? span * 0.1 : 5;
  const dMin = minPct - pad;
  const dMax = maxPct + pad;
  const maxLen = Math.max(...lines.map((l) => l.rets.length));
  const xAt = (i, len) => padL + (i / Math.max(1, len - 1)) * (W - padL - padR);
  const yAt = (v) => H - padB - ((v - dMin) / (dMax - dMin)) * (H - padT - padB);

  let svg = '';
  for (let i = 0; i <= 3; i++) {
    const v = dMin + ((dMax - dMin) * i) / 3;
    const y = yAt(v);
    svg += `<line x1="${padL}" x2="${W - padR}" y1="${f1(y)}" y2="${f1(y)}" stroke="${pal.grid}" stroke-width="1"/>`;
    svg += `<text x="${padL - 5}" y="${f1(y + 3)}" text-anchor="end" fill="${pal.axisText}" font-family="Space Grotesk, sans-serif" font-size="9" font-weight="600">${pctText(v, 0)}</text>`;
  }
  const y0 = yAt(0);
  svg += `<line x1="${padL}" x2="${W - padR}" y1="${f1(y0)}" y2="${f1(y0)}" stroke="${pal.todayLine}" stroke-width="1.2" stroke-dasharray="4 3"/>`;

  for (const l of lines) {
    const pts = l.rets.map((v, i) => [xAt(i, l.rets.length), yAt(v)]);
    svg += `<path d="${pathOf(pts)}" fill="none" stroke="${l.color}" stroke-width="2.2" stroke-linecap="round" stroke-linejoin="round"/>`;
  }

  if (ui.raceScrubIdx !== null) {
    const idx = clamp(ui.raceScrubIdx, 0, maxLen - 1);
    const sx = xAt(idx, maxLen);
    svg += `<line x1="${f1(sx)}" x2="${f1(sx)}" y1="${padT}" y2="${H - padB}" stroke="${pal.crosshair}" stroke-width="1.1" stroke-dasharray="3 3"/>`;
    const sampleDate = lines[0].dates[Math.min(idx, lines[0].dates.length - 1)] || '';
    $('raceReadout').textContent = tr(sampleDate ? `${formatShortDate(sampleDate)} • ` + lines.map((l) => `${l.ticker} ${pctText(l.rets[Math.min(idx, l.rets.length - 1)], 1)}`).join(' | ') : 'Comparing returns');
  } else {
    $('raceReadout').textContent = tr('Hover or tap chart to compare returns');
  }
  $('relativeRaceSvg').innerHTML = svg;
}

function renderAllocationDriftBar() {
  const host = $('allocationDriftBar');
  const active = derived.pf.holdings.filter((h) => h.units > 0 && h.currentValueIDR > 0);
  if (!active.length) {
    host.style.display = 'none';
    return;
  }
  host.style.display = '';
  const segs = active.map((h, i) =>
    `<div class="alloc-seg" style="width:${(h.actualAllocBps / 100).toFixed(2)}%;background:${RACE_COLORS[i % RACE_COLORS.length]}" title="${esc(h.ticker)} ${bpsText(h.actualAllocBps)}"></div>`
  ).join('');
  const badges = active.map((h) => {
    const driftPct = h.driftBps / 100;
    const cls = Math.abs(driftPct) <= 2 ? 'ok' : driftPct > 0 ? 'over' : 'under';
    const label = Math.abs(driftPct) <= 2
      ? 'On Target'
      : `${driftPct > 0 ? '+' : ''}${driftPct.toFixed(1)}% ${driftPct > 0 ? 'Overweight' : 'Underweight'}`;
    return `<span class="alloc-badge ${cls}">${esc(h.ticker)}: ${label}</span>`;
  }).join('');
  host.innerHTML = `<div class="card-title-row" style="margin-bottom:4px;"><span class="micro-label">Portfolio Weight vs Target</span><span class="micro-label">${active.length} Active</span></div><div class="alloc-stack">${segs}</div><div class="alloc-badges">${badges}</div>`;
}

function renderHoldingSparkline(svgEl, entry, pal) {
  if (!svgEl || !entry) return;
  const closes = entryClosesIDR(entry).slice(-30).map((r) => r.close);
  if (!closes.length) { svgEl.innerHTML = ''; return; }
  const proj = Array.isArray(entry.projection90d) ? entry.projection90d.slice(0, 31) : [];
  const last = closes[closes.length - 1];
  const fut = proj.map((p) => last * p.expectedMult);
  const all = closes.concat(fut);
  let lo = Math.min(...all);
  let hi = Math.max(...all);
  if (hi - lo < 1e-6) { lo -= 1; hi += 1; }
  const W = 128;
  const H = 30;
  const total = Math.max(2, closes.length + fut.length - 1);
  const xAt = (i) => 2 + (i / (total - 1)) * (W - 4);
  const yAt = (v) => H - 3 - ((v - lo) / (hi - lo)) * (H - 6);
  const cPts = closes.map((v, i) => [xAt(i), yAt(v)]);
  const fPts = fut.map((v, i) => [xAt(closes.length - 1 + i), yAt(v)]);
  const color = regimeColor(entry.signal, pal);
  let s = '';
  if (cPts.length > 1) s += `<path d="${pathOf(cPts)}" fill="none" stroke="${color}" stroke-width="1.6" stroke-linecap="round"/>`;
  if (fPts.length > 1) s += `<path d="${pathOf(fPts)}" fill="none" stroke="${color}" stroke-width="1.4" stroke-dasharray="3 2" opacity="0.8"/>`;
  svgEl.innerHTML = s;
}

function renderBacktest() {
  const m = previewMarket || market;
  const rows = pfTickers().map((t) => ({ t, e: m[t] })).filter((x) => x.e);
  const hits = rows.map((r) => r.e.backtest30d.hitRatePct).filter((v) => v !== null && v !== undefined);
  const errs = rows.map((r) => r.e.backtest30d.mapePct).filter((v) => v !== null && v !== undefined);
  $('btHitRate').textContent = hits.length ? `${Math.round(hits.reduce((a, v) => a + v, 0) / hits.length)}%` : '—';
  $('btAvgError').textContent = errs.length ? `${(errs.reduce((a, v) => a + v, 0) / errs.length).toFixed(1)}%` : '—';

  $('backtestList').innerHTML = rows.map(({ t, e }) => {
    const b = e.backtest30d;
    return `<div class="list-item"><div class="list-item-main">
      <div><div class="item-title">${esc(t)}</div>
      <div class="item-sub"><span class="signal-badge ${e.signal.toLowerCase()}">${esc(e.signal)}</span></div></div>
      <div class="tabular" style="text-align:right;font-size:12px;font-weight:700;">Hit ${b.hitRatePct === null ? '—' : b.hitRatePct + '%'}<br><span style="color:var(--ink-secondary);font-weight:600;">Err ${b.mapePct === null ? '—' : b.mapePct + '%'}</span></div>
    </div></div>`;
  }).join('');
}

function pfTickers() {
  return derived.pf.holdings.map((h) => h.ticker);
}

function renderHoldings() {
  const { pf } = derived;
  const host = $('holdingsContainer');
  $('holdingsCount').textContent = tr(`${pf.holdings.length} asset${pf.holdings.length === 1 ? '' : 's'}`);
  $('holdingsEmpty').style.display = pf.holdings.length ? 'none' : '';
  $('holdingsEmpty').textContent = tr('No holdings yet — log your first buy above.') ;
  host.innerHTML = '';
  const tpl = $('holdingTemplate');
  const m = previewMarket || market;

  for (const h of pf.holdings) {
    const node = tpl.content.firstElementChild.cloneNode(true);
    node.dataset.ticker = h.ticker;
    const f = (name) => node.querySelector(`[data-field="${name}"]`);

    f('ticker').textContent = h.ticker;
    const traded = h.units > 0 || h.realizedPnLIDR !== 0 || state.investmentTrades.some((x) => x.ticker === h.ticker);
    const tr0 = trackedAsset(h.ticker);
    const nameBit = tr0 && tr0.name ? `${tr0.name} • ` : '';
    const srcBit = m[h.ticker] && m[h.ticker].source === 'manual' ? ' • manual price' : '';
    f('meta').textContent = tr(`${nameBit}${h.assetType} • ${h.units > 0 ? unitsLabel(h) : traded ? 'closed position' : 'No trades yet'}${srcBit}`);
    const rm = f('removeBtn');
    if (rm) {
      rm.dataset.ticker = h.ticker;
      rm.setAttribute('aria-label', `Remove ${h.ticker}`);
      const armed = ui.removeArmed === h.ticker;
      rm.classList.toggle('armed', armed);
      rm.textContent = armed ? tr('Tap again to remove') : '✕';
    }
    f('value').textContent = money(h.currentValueIDR);

    const sig = f('signal');
    sig.textContent = tr(h.signal);
    sig.className = `signal-badge ${h.signal.toLowerCase()}`;

    f('avgCost').textContent = h.units > 0 ? money(h.avgBuyPriceIDR) : '—';
    const pnl = f('pnl');
    pnl.textContent = h.units > 0 ? `${signedCompact(h.unrealizedPnLIDR)} (${pctText(h.unrealizedPnLPct, 1)})` : '—';
    pnl.className = `tabular holding-num ${h.units > 0 ? pnlClass(h.unrealizedPnLIDR) : ''}`;
    const rl = f('realized');
    rl.textContent = signedCompact(h.realizedPnLIDR);
    rl.className = `tabular holding-num ${pnlClass(h.realizedPnLIDR)}`;

    const drift = h.driftBps;
    const dText = f('drift');
    dText.textContent = `${bpsText(h.actualAllocBps)} vs ${bpsText(h.targetAllocBps)} (${drift > 0 ? '+' : ''}${(drift / 100).toFixed(1)} pts)`;
    dText.className = `tabular drift-text ${h.targetAllocBps > 0 && Math.abs(drift) > 500 ? 'neg' : ''}`;
    f('driftActual').style.width = `${clamp(h.actualAllocBps / 100, 0, 100)}%`;
    f('driftTarget').style.left = `calc(${clamp(h.targetAllocBps / 100, 0, 100)}% - 1.5px)`;

    const input = f('targetInput');
    input.value = (h.targetAllocBps / 100).toString();
    input.dataset.ticker = h.ticker;
    input.setAttribute('aria-label', `${h.ticker} target weight percent`);

    const sw = f('includeSwitch');
    sw.classList.toggle('on', h.includeInTimeline);
    sw.setAttribute('aria-checked', String(h.includeInTimeline));
    sw.dataset.ticker = h.ticker;
    sw.setAttribute('aria-label', `Include ${h.ticker} in Timeline`);

    const diag = f('diagBtn');
    diag.dataset.infoTitle = `${h.ticker} diagnostics`;
    diag.dataset.infoBody = m[h.ticker] ? diagnosticsText(h.ticker) : 'No price history for this ticker yet.';
    diag.setAttribute('aria-label', `Explain ${h.ticker} diagnostics`);
    renderHoldingSparkline(f('sparkline'), m[h.ticker], getChartPalette());
    if (node.querySelectorAll) node.querySelectorAll('[data-i18n]').forEach((el) => { if (el.dataset && el.dataset.i18n) el.textContent = t(el.dataset.i18n); });
    host.appendChild(node);
  }
}

/* ---- add / remove assets ---------------------------------------------------- */

function presetResolved(p) {
  return normalizeAssetTicker(p.symbol, p.market);
}

function renderAssetPresets() {
  const q = String(ui.assetQuery || '').trim().toLowerCase();
  const tracked = new Set((state.assets || []).map((a) => a.ticker));
  const rows = ASSET_PRESETS.filter((p) => !q || p.symbol.toLowerCase().includes(q) || p.name.toLowerCase().includes(q));
  if (!rows.length) {
    $('assetPresetList').innerHTML = `<div class="empty-state">${esc(tr('No matching assets — use a custom ticker below'))}</div>`;
    return;
  }
  let html = '';
  let group = '';
  for (const p of rows) {
    if (p.group !== group) {
      group = p.group;
      html += `<span class="micro-label asset-group-title">${esc(tr(ASSET_GROUP_LABEL[group] || group))}</span>`;
    }
    const r = presetResolved(p);
    const has = r && tracked.has(r.ticker);
    html += `<button type="button" class="asset-preset-row" data-asset-preset="${esc(p.symbol)}"${has ? ' disabled' : ''}>
      <span class="asset-preset-main"><strong>${esc(p.symbol)}</strong><span>${esc(p.name)}</span></span>
      <span class="asset-preset-tag">${has ? esc('✓ ' + tr('Added')) : esc('+ ' + tr('Add Asset'))}</span></button>`;
  }
  $('assetPresetList').innerHTML = html;
}

function readAssetForm() {
  const market = $('assetMarketSelect').value || 'US';
  const norm = normalizeAssetTicker($('assetTickerInput').value, market);
  return { market, norm };
}

/** Reads the optional initial position. empty -> nothing typed; spec is the raw entry, units need a price. */
function readAssetPosition(norm) {
  const mode = ui.assetQtyMode === 'units' ? 'units' : 'amount';
  if (mode === 'amount') {
    const amountIDR = parseSmartAmount($('assetAmountInput').value, 'IDR', fxr());
    if (!($('assetAmountInput').value || '').trim()) return { empty: true };
    return Number.isFinite(amountIDR) && amountIDR > 0 ? { spec: { mode, amountIDR } } : { error: 'Amount must be above 0' };
  }
  const raw = String($('assetUnitsInput').value || '').trim();
  if (!raw) return { empty: true };
  const qty = Number(raw.replace(',', '.'));
  if (!(qty > 0)) return { error: 'Quantity must be above 0' };
  const isLot = !!norm && norm.assetType === 'IDX' && $('assetUnitKindSelect').value === 'LOT';
  return { spec: { mode, qty, isLot } };
}

function renderAssetQtyHint() {
  const { norm } = readAssetForm();
  const hint = $('assetQtyHint');
  hint.classList.remove('asset-error');
  const amountMode = ui.assetQtyMode !== 'units';
  $('assetQtyAmountBtn').classList.toggle('active', amountMode);
  $('assetQtyUnitsBtn').classList.toggle('active', !amountMode);
  $('assetQtyAmountBtn').setAttribute('aria-pressed', String(amountMode));
  $('assetQtyUnitsBtn').setAttribute('aria-pressed', String(!amountMode));
  $('assetQtyAmountRow').hidden = !amountMode;
  $('assetQtyUnitsRow').hidden = amountMode;
  $('assetUnitKindWrap').hidden = !(norm && norm.assetType === 'IDX');
  const pos = readAssetPosition(norm);
  if (pos.empty || !norm) { hint.textContent = tr('Leave empty to add the asset without a position.'); return; }
  if (pos.error) { hint.textContent = tr(pos.error); hint.classList.add('asset-error'); return; }
  const manual = parsePriceNumber($('assetPriceInput').value);
  const price = entryPriceIDR(norm.ticker, norm.nativeCurrency, Number.isFinite(manual) && manual > 0 ? manual : 0);
  if (!(price > 0)) {
    hint.textContent = tr(resolveMarketProxyUrl(state) ? 'Live price will be fetched to size the position.' : 'Enter a manual price to size the position.');
    return;
  }
  const units = initialUnits(pos.spec, norm.assetType, price);
  if (units <= 0) { hint.textContent = tr('Quantity too small'); hint.classList.add('asset-error'); return; }
  const gross = Math.round((units / unitScale(norm.assetType)) * price);
  const word = norm.assetType === 'CRYPTO' ? norm.ticker : shareWord();
  hint.textContent = `≈ ${fmtUnits(units, norm.assetType)} ${word} @ ${money(price)} = ${money(gross)}`;
}

function renderAssetResolvedHint() {
  const { norm } = readAssetForm();
  const hint = $('assetResolvedHint');
  hint.classList.remove('asset-error');
  if (!$('assetTickerInput').value.trim()) hint.textContent = tr('Type a symbol — IDX tickers get .JK automatically.');
  else if (!norm) { hint.textContent = tr('That ticker looks invalid'); hint.classList.add('asset-error'); }
  else hint.textContent = `→ ${norm.ticker} • ${norm.assetType === 'IDX' ? 'IDX' : norm.assetType === 'CRYPTO' ? 'Crypto' : 'US / Global'} • ${norm.nativeCurrency}`;
  renderAssetQtyHint();
}

function openAddAsset() {
  ui.assetQuery = '';
  $('assetSearchInput').value = '';
  $('assetTickerInput').value = '';
  $('assetTargetInput').value = '';
  $('assetPriceInput').value = '';
  $('assetAmountInput').value = '';
  $('assetUnitsInput').value = '';
  $('assetUnitKindSelect').value = 'UNIT';
  ui.assetQtyMode = 'amount';
  renderAssetPresets();
  renderAssetResolvedHint();
  openModal('addAssetModal');
}

/** Track a new asset (any number). Returns true when added. */
/** Initial position: { mode: 'amount'|'units', amountIDR, qty, isLot } -> integer units at a given IDR price. */
function initialUnits(spec, assetType, priceIDR) {
  if (!spec || !(priceIDR > 0)) return 0;
  return spec.mode === 'amount' ? amountToUnits(spec.amountIDR, priceIDR, assetType) : qtyToUnits(spec.qty, assetType, !!spec.isLot);
}

/** Price (IDR) usable right now for a not-yet-tracked asset: manual price, else any cached/seed quote. */
function entryPriceIDR(ticker, nativeCurrency, manualPrice) {
  if (manualPrice > 0) return Math.round(nativeCurrency === 'USD' ? manualPrice * fxr() : manualPrice);
  const e = market[ticker];
  return e && e.latestPriceIDR > 0 ? e.latestPriceIDR : 0;
}

function makeInitialTrade(spec, ticker, assetType, priceIDR) {
  const units = initialUnits(spec, assetType, priceIDR);
  if (units <= 0) return null;
  return { id: genId('tr'), date: todayISO(), action: 'BUY', ticker, assetType, units, pricePerUnitIDR: priceIDR, feeIDR: 0 };
}

function addAsset({ ticker, assetType, nativeCurrency, name = '', manualPrice = 0, targetBps = 0, initial = null }) {
  if (trackedAsset(ticker)) { toast(`${ticker} ${tr('is already tracked')}`); return false; }
  const priceNow = initial ? entryPriceIDR(ticker, nativeCurrency, manualPrice) : 0;
  const trade = initial && priceNow > 0 ? makeInitialTrade(initial, ticker, assetType, priceNow) : null;
  commit('Asset added', () => {
    state.assets.push({ ticker, name, assetType, nativeCurrency, manualPrice: Math.max(0, manualPrice || 0) });
    if (!us().assetPrefs[ticker]) us().assetPrefs[ticker] = { targetAllocBps: 0, includeInTimeline: true };
    if (targetBps > 0) us().assetPrefs[ticker].targetAllocBps = clamp(Math.round(targetBps), 0, 10000);
    if (trade) state.investmentTrades.push(trade);
  }, { market: true });
  if (resolveMarketProxyUrl(state)) {
    syncMarketQuotes([ticker], true).then((res) => {
      if (res && res.ok) toast(`Live history loaded for ${ticker}`, null, 3200);
      if (initial && !trade) {
        // no price was known when the asset was added: size the position from the freshly loaded quote
        const late = makeInitialTrade(initial, ticker, assetType, latestPriceFor(ticker));
        if (late && trackedAsset(ticker)) commit('Position added', () => { state.investmentTrades.push(late); });
        else toast("Couldn't get a price — asset added without a position");
      }
    });
  }
  return true;
}

function removeAsset(ticker) {
  commit('Asset removed', () => {
    state.assets = state.assets.filter((a) => a.ticker !== ticker);
    state.investmentTrades = state.investmentTrades.filter((t) => t.ticker !== ticker);
    delete us().assetPrefs[ticker];
  }, { market: true });
  if (ui.techTicker === ticker) ui.techTicker = null;
  ui.removeArmed = null;
}

function bindAssets() {
  $('addAssetBtn').addEventListener('click', openAddAsset);
  $('investEmptyAddBtn').addEventListener('click', openAddAsset);
  $('assetSearchInput').addEventListener('input', () => { ui.assetQuery = $('assetSearchInput').value; renderAssetPresets(); });
  $('assetPresetList').addEventListener('click', (e) => {
    const btn = e.target.closest('[data-asset-preset]');
    if (!btn) return;
    const p = ASSET_PRESETS.find((x) => x.symbol === btn.dataset.assetPreset);
    const r = p && presetResolved(p);
    if (!r) return;
    addAsset({ ...r, name: p.name });
    renderAssetPresets();
  });
  $('assetMarketSelect').addEventListener('change', renderAssetResolvedHint);
  $('assetTickerInput').addEventListener('input', renderAssetResolvedHint);
  $('assetQtyAmountBtn').addEventListener('click', () => { ui.assetQtyMode = 'amount'; renderAssetQtyHint(); });
  $('assetQtyUnitsBtn').addEventListener('click', () => { ui.assetQtyMode = 'units'; renderAssetQtyHint(); });
  for (const id of ['assetAmountInput', 'assetUnitsInput', 'assetPriceInput']) $(id).addEventListener('input', renderAssetQtyHint);
  $('assetUnitKindSelect').addEventListener('change', renderAssetQtyHint);
  $('assetAddSubmitBtn').addEventListener('click', () => {
    const { norm } = readAssetForm();
    if (!$('assetTickerInput').value.trim()) { toast('Enter a ticker symbol'); return; }
    if (!norm) { toast('That ticker looks invalid'); return; }
    const price = parsePriceNumber($('assetPriceInput').value);
    const target = numOr($('assetTargetInput').value, 0);
    const manualPrice = Number.isFinite(price) && price > 0 ? price : 0;
    const pos = readAssetPosition(norm);
    if (pos.error) { toast(pos.error); return; }
    if (pos.spec && !(entryPriceIDR(norm.ticker, norm.nativeCurrency, manualPrice) > 0) && !resolveMarketProxyUrl(state)) {
      toast('Enter a manual price to size the position');
      return;
    }
    const ok = addAsset({ ...norm, manualPrice, targetBps: target * 100, initial: pos.spec || null });
    if (ok) closeModal('addAssetModal');
  });
  $('holdingsContainer').addEventListener('click', (e) => {
    const btn = e.target.closest('[data-field="removeBtn"]');
    if (!btn) return;
    const t = btn.dataset.ticker;
    const h = derived.pf.holdings.find((x) => x.ticker === t);
    if (h && h.units > 0 && ui.removeArmed !== t) {
      ui.removeArmed = t;
      renderHoldings();
      toast('Tap again to remove', null, 3500);
      setTimeout(() => { if (ui.removeArmed === t) { ui.removeArmed = null; renderHoldings(); } }, 4000);
      return;
    }
    removeAsset(t);
  });
}

/* ---- trade parser ---------------------------------------------------------- */

function parsePriceNumber(raw) {
  const s = String(raw).trim().replace(/\$|\s|rp/gi, '');
  if (!s) return NaN;
  if (/^\d{1,3}(,\d{3})+(\.\d+)?$/.test(s)) return Number(s.replace(/,/g, ''));
  if (/^\d{1,3}(\.\d{3})+(,\d+)?$/.test(s)) return Number(s.replace(/\./g, '').replace(',', '.'));
  if (/^\d+(\.\d+)?$/.test(s)) return Number(s);
  if (/^\d+,\d{1,2}$/.test(s)) return Number(s.replace(',', '.'));
  return NaN;
}

function latestPriceFor(ticker) {
  const e = (previewMarket || market)[ticker];
  if (e && e.latestPriceIDR > 0) return e.latestPriceIDR;
  const trades = state.investmentTrades.filter((t) => t.ticker === ticker && t.pricePerUnitIDR > 0);
  return trades.length ? trades[trades.length - 1].pricePerUnitIDR : 0;
}

/**
 * "5 lot BBCA.JK @ 9850" | "2 NVDA @ 138" | "0.05 BTC @ 94500" | "0.05 BTC"
 * IDX prices are Rupiah; US & crypto prices are USD (converted with the FX rate).
 */
function parseTradeInput(raw, side) {
  const s = String(raw).trim().replace(/\s+/g, ' ');
  if (!s) return { empty: true };
  const unitRe = '(?:(lots?|lembar|shares?|sh)\\b)?';
  const priceRe = '(?:@\\s*\\$?\\s*([\\d.,]+\\s*[a-z]*))?';
  let m = new RegExp(`^([\\d.,]+)\\s*${unitRe}\\s*([a-z][a-z0-9.\\-]*)\\s*${priceRe}$`, 'i').exec(s);
  let qtyS; let unitS; let tickerS; let priceS;
  if (m) {
    [, qtyS, unitS, tickerS, priceS] = m;
  } else {
    m = new RegExp(`^([a-z][a-z0-9.\\-]*)\\s+([\\d.,]+)\\s*${unitRe}\\s*${priceRe}$`, 'i').exec(s);
    if (!m) return { ok: false, error: 'Try: 5 lot BBCA.JK @ 9850  or  0.05 BTC' };
    [, tickerS, qtyS, unitS, priceS] = m;
  }

  let ticker = tickerS.toUpperCase();
  const pairBase = ticker.replace(/-USDT?$/, '');
  if (pairBase !== ticker && (market[pairBase] || CRYPTO_SET.has(pairBase))) ticker = pairBase;
  if (!market[ticker] && market[`${ticker}.JK`]) ticker = `${ticker}.JK`;
  const assetType = assetTypeFor(ticker);
  const qty = Number(String(qtyS).replace(',', '.'));
  if (!(qty > 0)) return { ok: false, error: 'Quantity must be above 0' };
  const isLot = unitS && /^lot/i.test(unitS);
  if (isLot && assetType === 'CRYPTO') return { ok: false, error: 'Crypto is traded in coins, not lots' };
  if (isLot && assetType !== 'IDX') return { ok: false, error: 'Lots only apply to IDX stocks' };
  const units = qtyToUnits(qty, assetType, !!isLot); // fractional quantities are fine (6 decimals, crypto 8)
  if (units <= 0) return { ok: false, error: 'Quantity too small' };

  let priceIDR = 0;
  let priceSource = 'cached';
  if (priceS) {
    priceSource = 'typed';
    const hasSuffix = /[a-z]/i.test(priceS);
    if (assetType === 'IDX') {
      priceIDR = hasSuffix ? parseSmartAmount(priceS, 'IDR', fxr()) : Math.round(parsePriceNumber(priceS));
    } else {
      priceIDR = hasSuffix ? parseSmartAmount(priceS, 'USD', fxr()) : Math.round(parsePriceNumber(priceS) * fxr());
    }
  } else {
    priceIDR = latestPriceFor(ticker);
  }
  if (!(priceIDR > 0)) return { ok: false, error: `No price known for ${ticker} — add "@ price"` };

  const gross = Math.round((units / unitScale(assetType)) * priceIDR);
  const held = derived ? (derived.pf.holdings.find((h) => h.ticker === ticker) || { units: 0 }).units : 0;
  if (side === 'SELL' && units > held) {
    return { ok: false, error: `You hold only ${held > 0 ? unitsLabel({ units: held, assetType, ticker }) : 'none of ' + ticker}` };
  }
  return { ok: true, ticker, assetType, units, priceIDR, priceSource, gross };
}

function renderTradePreview() {
  const side = ui.tradeSide;
  $('tradeBuyBtn').classList.toggle('active', side === 'BUY');
  $('tradeSellBtn').classList.toggle('active', side === 'SELL');
  $('tradeBuyBtn').setAttribute('aria-pressed', String(side === 'BUY'));
  $('tradeSellBtn').setAttribute('aria-pressed', String(side === 'SELL'));
  $('tradeCommitBtn').textContent = tr(side === 'BUY' ? 'Log Buy' : 'Log Sell');
  $('tradeCommitBtn').classList.toggle('emerald', side === 'BUY');

  const box = $('tradePreview');
  const p = parseTradeInput($('tradeInput').value, side);
  $('tradeCommitBtn').disabled = !p.ok;
  box.className = 'trade-preview';
  if (p.empty) {
    box.textContent = tr('Type a trade — price is optional (uses the latest cached price).');
  } else if (!p.ok) {
    box.textContent = p.error;
    box.classList.add('err');
  } else {
    const fee = parseAmt($('tradeFeeInput').value);
    const total = side === 'BUY' ? p.gross + fee : p.gross - fee;
    let line = `${side} ${fmtUnits(p.units, p.assetType)} ${p.ticker} @ ${money(p.priceIDR)}${p.priceSource === 'cached' ? ' (cached)' : ''} = ${money(total)}`;
    if (side === 'BUY' && $('tradeCashCheck').checked && total > us().liquidBalance) line += ' • exceeds cash';
    box.textContent = line;
    box.classList.add(side === 'BUY' && $('tradeCashCheck').checked && total > us().liquidBalance ? 'err' : 'ok');
  }
}

function commitTrade() {
  const side = ui.tradeSide;
  const p = parseTradeInput($('tradeInput').value, side);
  if (!p.ok) return;
  const fee = Math.max(0, parseAmt($('tradeFeeInput').value));
  const date = $('tradeDateInput').value && $('tradeDateInput').value <= todayISO() ? $('tradeDateInput').value : todayISO();
  const cash = $('tradeCashCheck').checked;
  const isNewTicker = !trackedAsset(p.ticker);
  commit(`${side === 'BUY' ? 'Bought' : 'Sold'} ${p.ticker}${cash ? ' • cash updated' : ''}`, () => {
    state.investmentTrades.push({
      id: genId('tr'), date, action: side, ticker: p.ticker, assetType: p.assetType,
      units: p.units, pricePerUnitIDR: p.priceIDR, feeIDR: fee,
    });
    if (!us().assetPrefs[p.ticker]) us().assetPrefs[p.ticker] = { targetAllocBps: 0, includeInTimeline: true };
    if (!trackedAsset(p.ticker)) {
      state.assets.push({ ticker: p.ticker, name: '', assetType: p.assetType, nativeCurrency: p.assetType === 'IDX' ? 'IDR' : 'USD', manualPrice: 0 });
    }
    if (cash) us().liquidBalance += side === 'BUY' ? -(p.gross + fee) : p.gross - fee;
  }, { market: true });
  $('tradeInput').value = '';
  $('tradeFeeInput').value = '';
  renderTradePreview();
  if (isNewTicker && resolveMarketProxyUrl(state)) {
    syncMarketQuotes([p.ticker], true).then((res) => {
      if (res && res.ok) toast(`Live history loaded for ${p.ticker}`, null, 3200);
    });
  }
}

/* ========================================================================== */
/* RENDER: plan & vaults                                                       */
/* ========================================================================== */

function monthSpent(category) {
  const key = todayISO().slice(0, 7);
  return state.transactions
    .filter((t) => t.type === 'expense' && t.category === category && t.date.slice(0, 7) === key)
    .reduce((a, t) => a + t.amount, 0);
}

function syncSplitUI(except = null) {
  const d = ui.splitDraft;
  const sum = d.needs + d.wants + d.savings;
  const rows = [['needs', 'Needs'], ['wants', 'Wants'], ['savings', 'Savings']];
  for (const [k, K] of rows) {
    const input = $(`input${K}Pct`);
    const slider = $(`slider${K}Pct`);
    if (input !== except) input.value = (d[k] / 100).toFixed(2);
    if (slider !== except) slider.value = d[k] / 100;
    $(`lbl${K}Pct`).textContent = bpsText(d[k]);
  }
  const total = Math.max(sum, 1);
  $('segNeeds').style.width = `${(d.needs / total) * 100}%`;
  $('segWants').style.width = `${(d.wants / total) * 100}%`;
  $('segSavings').style.width = `${(d.savings / total) * 100}%`;

  const ok = sum === 10000;
  const banner = $('splitGuardBanner');
  banner.className = `split-guard-banner ${ok ? 'ok' : sum > 10000 ? 'error' : 'warn'}`;
  $('splitGuardText').textContent = tr(ok
    ? '🔒 100.00% • Balanced'
    : `${(sum / 100).toFixed(2)}% • ${sum > 10000 ? 'over by' : 'short by'} ${(Math.abs(sum - 10000) / 100).toFixed(2)}%`);
  $('applySplitBtn').disabled = !ok || (!ui.splitDirty);
  $('applySplitBtn').textContent = tr(ok ? 'Apply Split (100.00%)' : 'Fix total to 100.00%');

  const inc = us().monthlyIncome;
  const budget = (k) => Math.round((inc * d[k]) / 10000);
  $('remNeedsVal').textContent = money(budget('needs') - monthSpent('Needs'));
  $('remWantsVal').textContent = money(budget('wants') - monthSpent('Wants'));
  $('remSavingsVal').textContent = money(budget('savings'));
}

function renderPlan() {
  const { tl } = derived;
  const cap = us().dailyCapConfig;
  const capped = cap.mode === 'capped';
  $('capAutoBtn').classList.toggle('active', !capped);
  $('capCustomBtn').classList.toggle('active', capped);
  $('capAutoBtn').setAttribute('aria-pressed', String(!capped));
  $('capCustomBtn').setAttribute('aria-pressed', String(capped));
  $('capCustomRow').style.display = capped ? 'flex' : 'none';
  $('capReadout').textContent = tr(capped
    ? `Custom cap ${money(cap.customDailyCapIDR)}/day → routine pace ${money(tl.routineDailyBurn)}/day`
    : `Auto pace from your last 30 days → ${money(tl.routineDailyBurn)}/day`);
  if (document.activeElement !== $('capCustomInput')) {
    $('capCustomInput').value = cap.customDailyCapIDR > 0 ? editable(cap.customDailyCapIDR) : '';
  }

  const q = cap.weeklyNoSpendTarget;
  $('quotaLabel').textContent = tr(`${q} day${q === 1 ? '' : 's'} / week`);
  $$('#quotaChips .quota-chip').forEach((b) => b.classList.toggle('active', Number(b.dataset.quota) === q));

  if (!ui.splitDirty || !ui.splitDraft) ui.splitDraft = { ...us().splitBps };
  syncSplitUI();

  renderWishlist();
  renderPayday();
  renderRecurring();
}

function renderWishlist() {
  $('wishCountBadge').textContent = state.wishlist.length;
  const host = $('wishlistContainer');
  if (!state.wishlist.length) {
    host.innerHTML = `<div class="empty-state">${esc(tr('No wishes yet — add one to see how it bends your timeline.'))}</div>`;
    return;
  }
  host.innerHTML = state.wishlist
    .slice()
    .sort((a, b) => a.targetDays - b.targetDays)
    .map((w) => {
      const when = w.expired ? `<span class="cat-tag Wants">${esc(tr('Date passed'))}</span>` : `<span>${esc(tr(`in ${w.targetDays}d • ${formatShortDate(w.targetDate)}`))}</span>`;
      return `<div class="list-item"><div class="list-item-main">
        <div class="act-row"><span class="act-ico wish" aria-hidden="true">🎁</span><div>
          <div class="item-title">${esc(w.name)}</div>
          <div class="item-sub tabular"><span>${esc(money(w.cost))}</span>${when}</div></div></div>
        <div class="row-actions">
          <button type="button" class="icon-btn small" data-wish-edit="${esc(w.id)}" aria-label="Edit ${esc(w.name)}">✎</button>
          <button type="button" class="switch-toggle${w.enabled ? ' on' : ''}" role="switch" aria-checked="${w.enabled}" data-wish-toggle="${esc(w.id)}" aria-label="Simulate ${esc(w.name)} on timeline"${w.expired ? ' disabled' : ''}><span class="switch-knob"></span></button>
        </div></div></div>`;
    }).join('');
}

function renderPayday() {
  const dom = us().paydayDom;
  const interval = us().paydayMode === 'interval';
  $('paydayModeDomBtn').classList.toggle('active', !interval);
  $('paydayModeIntervalBtn').classList.toggle('active', interval);
  $('paydayModeDomBtn').setAttribute('aria-pressed', String(!interval));
  $('paydayModeIntervalBtn').setAttribute('aria-pressed', String(interval));
  $('paydayDomField').style.display = interval ? 'none' : '';
  $('paydayIntervalField').style.display = interval ? '' : 'none';
  $('paydayAnchorField').style.display = interval ? '' : 'none';
  if (document.activeElement !== $('paydayIntervalInput')) $('paydayIntervalInput').value = us().paydayIntervalDays;
  if (document.activeElement !== $('paydayAnchorInput')) $('paydayAnchorInput').value = us().paydayAnchorISO || '';
  if (document.activeElement !== $('paydayDomInput')) $('paydayDomInput').value = dom;
  if (document.activeElement !== $('monthlyIncomeInput')) $('monthlyIncomeInput').value = us().monthlyIncome > 0 ? editable(us().monthlyIncome) : '';
  const next = nextPaydayFromConfig(todayISO(), paydayConfigFrom(us(), todayISO()));
  const days = diffDaysISO(todayISO(), next);
  $('nextPaydayText').textContent = tr(`Next payday ${formatShortDate(next)} • in ${days} day${days === 1 ? '' : 's'}`);
}

function recurringRow(s) {
  return `<div class="list-item"><div class="list-item-main">
    <div class="act-row"><span class="act-ico ${s.kind === 'bill' ? 'needs' : 'sub'}" aria-hidden="true">${s.kind === 'bill' ? '🧾' : '🔁'}</span><div>
      <div class="item-title">${esc(s.name)}</div>
      <div class="item-sub tabular"><span>${esc(tr(`${money(s.monthlyCost)}/mo`))}</span><span>${esc(tr(`• day ${s.billingDay}`))}</span>${s.disabledFromDate ? `<span class="cat-tag Wants">${esc(tr(`off from ${formatShortDate(s.disabledFromDate)}`))}</span>` : ''}</div>
      <div class="sub-disable-row"><label class="micro-label" for="subDis-${esc(s.id)}">Disable from</label><input type="date" id="subDis-${esc(s.id)}" class="text-input white" data-sub-disable="${esc(s.id)}" value="${esc(s.disabledFromDate || '')}" aria-label="Disable ${esc(s.name)} from date" /></div></div></div>
    <div class="row-actions">
      <button type="button" class="icon-btn small" data-sub-del="${esc(s.id)}" aria-label="Remove ${esc(s.name)}">✕</button>
      <button type="button" class="switch-toggle${s.active ? ' on' : ''}" role="switch" aria-checked="${s.active}" data-sub-toggle="${esc(s.id)}" aria-label="${esc(s.name)} active"><span class="switch-knob"></span></button>
    </div></div></div>`;
}

function renderRecurring() {
  const bills = state.subscriptions.filter((s) => s.kind === 'bill');
  const subs = state.subscriptions.filter((s) => s.kind !== 'bill');
  const sum = (list) => list.filter((s) => s.active).reduce((a, s) => a + s.monthlyCost, 0);
  $('recurringTotal').textContent = tr(`Bills ${money(sum(bills))} • Subs ${money(sum(subs))} per month`);
  $('billsContainer').innerHTML = bills.length ? bills.map(recurringRow).join('') : `<div class="empty-state">${esc(tr('No bills yet.'))}</div>`;
  $('subscriptionsContainer').innerHTML = subs.length ? subs.map(recurringRow).join('') : `<div class="empty-state">${esc(tr('No subscriptions yet.'))}</div>`;
}

/* ========================================================================== */
/* Master render                                                               */
/* ========================================================================== */

function renderAll() {
  LANG = us().language === 'id' ? 'id' : 'en';
  if (appliedLang !== LANG) { applyLanguage(); appliedLang = LANG; }
  recompute();
  lastRenderedDay = todayISO();
  renderHeader();
  renderHero();
  renderChart();
  updateLoggerPreview();
  renderHabitChips();
  renderRhythm();
  renderActivity();
  renderInsights();
  renderInvest();
  renderPlan();
  if ($('settingsModal').classList.contains('open')) fillSettings();
}

/** Repaint pieces affected by transient timeline previews (stress / pin / model). */
function renderPreviewFrame() {
  recompute();
  renderHero();
  renderChart();
  renderInsights();
  updateLoggerPreview();
}

/* ========================================================================== */
/* Tabs, modals, popover                                                       */
/* ========================================================================== */

function setTab(tab) {
  ui.tab = tab;
  closeInfo();
  for (const name of ['timeline', 'invest', 'plan']) {
    const panel = $(`tab-${name}`);
    const active = name === tab;
    panel.hidden = !active;
    panel.classList.toggle('active', active);
  }
  $$('.dock-tab').forEach((b) => {
    const on = b.dataset.tab === tab;
    b.classList.toggle('active', on);
    if (on) b.setAttribute('aria-current', 'page'); else b.removeAttribute('aria-current');
  });
  window.scrollTo(0, 0);
  if (tab === 'timeline') requestAnimationFrame(() => derived && renderChart());
  if (tab !== 'invest' && tour.active) endInvestTour();
  if (tab === 'invest') maybeAutoStartTour();
}

let lastFocus = null;
function openModal(id, focusFirst = true) {
  const m = $(id);
  lastFocus = document.activeElement;
  m.classList.add('open');
  if (focusFirst) {
    const first = m.querySelector('input:not([type=checkbox]):not([type=file]):not([type=hidden]), select');
    if (first) setTimeout(() => first.focus(), 60);
  }
}
function closeModal(id) {
  $(id).classList.remove('open');
  if (lastFocus && typeof lastFocus.focus === 'function') { try { lastFocus.focus(); } catch (err) { /* ignore */ } }
}
function anyModalOpen() {
  return $$('.modal-backdrop.open');
}

let infoBtn = null;
function openInfo(btn) {
  if (infoBtn === btn) { closeInfo(); return; }
  closeInfo();
  infoBtn = btn;
  $('infoPopoverTitle').textContent = tr(btn.dataset.infoTitle || 'Explainer');
  $('infoPopoverBody').textContent = btn.dataset.infoBody || '';
  $('infoPopover').hidden = false;
  btn.setAttribute('aria-expanded', 'true');
  $('infoPopoverClose').focus();
}
function closeInfo() {
  if (!infoBtn && $('infoPopover').hidden) return;
  $('infoPopover').hidden = true;
  if (infoBtn) {
    infoBtn.setAttribute('aria-expanded', 'false');
    try { infoBtn.focus(); } catch (err) { /* ignore */ }
  }
  infoBtn = null;
}

/* ========================================================================== */
/* Actions                                                                     */
/* ========================================================================== */

function txEffect(tx) {
  if (tx.date > todayISO()) return 0;
  return tx.type === 'income' ? tx.amount : -tx.amount;
}

function logEntry({ title, amount, category, type, date }) {
  if (!(amount > 0)) { toast('Enter an amount first'); return false; }
  const when = date && date <= todayISO() ? date : todayISO();
  const isIncome = type === 'income';
  const tx = {
    id: genId('tx'), date: when,
    title: (title || '').trim() || (isIncome ? 'Income' : category === 'Needs' ? 'Needs' : 'Spending'),
    amount, type: isIncome ? 'income' : 'expense', category: isIncome ? 'Income' : category, valueTag: null,
  };
  commit(`${isIncome ? 'Income' : 'Logged'} ${money(amount)}`, () => {
    state.transactions.push(tx);
    us().liquidBalance += txEffect(tx);
  });
  if (isIncome && amount >= Math.max(1, us().monthlyIncome) * 0.5) openPaydayModal(amount);
  return true;
}

function commitLogger() {
  const ok = logEntry({
    title: $('loggerTitleInput').value,
    amount: parseAmt($('loggerAmountInput').value),
    category: $('loggerCategorySelect').value,
    type: ui.txType,
    date: ui.txDateISO,
  });
  if (!ok) return;
  $('loggerAmountInput').value = '';
  $('loggerTitleInput').value = '';
  ui.txDateISO = '';
  $('datePickerDrawer').classList.remove('open');
  $('quickDatePillBtn').setAttribute('aria-expanded', 'false');
  updateLoggerPreview();
}

function openPaydayModal(amount) {
  ui.pendingPayday = amount;
  const sp = us().splitBps;
  const needs = Math.round((amount * sp.needs) / 10000);
  const wants = Math.round((amount * sp.wants) / 10000);
  const savings = amount - needs - wants;
  $('paydayAmountText').textContent = money(amount);
  $('paydayNeedsVal').textContent = money(needs);
  $('paydayWantsVal').textContent = money(wants);
  $('paydaySavingsVal').textContent = money(savings);
  ui.pendingPaydaySavings = savings;
  openModal('paydayModal', false);
}

function openBalanceModal(mode) {
  ui.balanceMode = mode;
  const floor = mode === 'floor';
  $('balanceModalTitle').textContent = tr(floor ? 'Protected Floor' : 'Adjust Liquid Balance');
  $('balanceModalDesc').textContent = tr(floor
    ? 'Money you never want the timeline to dip below. A breach warning appears if the forecast crosses it.'
    : 'Align your timeline with your real wallet, QRIS and bank totals without cluttering your spending log.');
  $('balanceModalInput').value = editable(floor ? us().lockedFloor : us().liquidBalance);
  openModal('balanceModal');
  $('balanceModalInput').select();
}

function openGoalModal() {
  const g = derived.tl.pin;
  $('goalPinAmountInput').value = editable(g.targetBalance);
  $('goalPinDayInput').value = g.dayOffset;
  openModal('goalPinModal');
}

function openEditTx(id) {
  const tx = state.transactions.find((t) => t.id === id);
  if (!tx) return;
  ui.editTxId = id;
  $('editTxTitleInput').value = tx.title;
  $('editTxAmountInput').value = editable(tx.amount);
  $('editTxCatSelect').value = tx.type === 'income' ? 'Income' : tx.category;
  $('editTxDateInput').value = tx.date;
  $('editTxDateInput').max = todayISO();
  openModal('editTxModal');
}

function openEditWish(id) {
  const w = state.wishlist.find((x) => x.id === id);
  if (!w) return;
  ui.editWishId = id;
  $('editWishNameInput').value = w.name;
  $('editWishCostInput').value = editable(w.cost);
  $('editWishDaysInput').value = Math.max(1, w.targetDays);
  $('editWishDateInput').value = w.targetDate;
  $('editWishDateInput').min = todayISO();
  openModal('editWishModal');
}

function setCurrency(c) {
  commit(null, () => { us().currency = c; });
}

/* ---- settings ---------------------------------------------------------------- */

function fillSettings() {
  const dark = us().theme !== 'light';
  $('setThemeDarkBtn').classList.toggle('active', dark);
  $('setThemeLightBtn').classList.toggle('active', !dark);
  $('setThemeDarkBtn').setAttribute('aria-pressed', String(dark));
  $('setThemeLightBtn').setAttribute('aria-pressed', String(!dark));
  const usd = ccy() === 'USD';
  $('setCcyIdrBtn').classList.toggle('active', !usd);
  $('setCcyUsdBtn').classList.toggle('active', usd);
  $('setCcyIdrBtn').setAttribute('aria-pressed', String(!usd));
  $('setCcyUsdBtn').setAttribute('aria-pressed', String(usd));
  if (document.activeElement !== $('fxRateInput')) $('fxRateInput').value = Number(fxr()).toLocaleString('id-ID', { maximumFractionDigits: 2 });
  const sw = $('privacyMaskSwitch');
  sw.classList.toggle('on', !!us().privacyMask);
  sw.setAttribute('aria-checked', String(!!us().privacyMask));
  if (document.activeElement !== $('hourlyWageInput')) $('hourlyWageInput').value = us().hourlyWage > 0 ? editable(us().hourlyWage) : '';
  renderCloud();
  ui.resetArmed = false;
  ui.clearArmed = false;
  $('resetDataBtn').textContent = tr('Reset to Demo Data');
  $('clearAllDataBtn').textContent = tr('Clear All Data (Start at Rp 0)');
}

async function handleExport(kind) {
  const res = kind === 'json' ? exportStateJSON(state) : exportTransactionsCSV(state);
  if (res.downloaded) {
    toast(kind === 'json' ? 'JSON backup downloaded' : 'CSV ledger downloaded');
    return;
  }
  const text = kind === 'json' ? res.json : res.csv;
  try {
    await navigator.clipboard.writeText(text);
    toast('Download blocked here — copied to clipboard instead', null, 5500);
  } catch (err) {
    toast('This WebView blocked the download — open the app in a full browser to export', null, 6000);
  }
}

function importBackup(file) {
  if (!file) return;
  const reader = new FileReader();
  reader.onerror = () => toast('Could not read that file');
  reader.onload = () => {
    let next;
    try {
      next = normalizeState(JSON.parse(String(reader.result)));
    } catch (err) {
      toast('That file is not a valid MyUang backup');
      return;
    }
    commit('Backup imported', () => {
      state = hydrateFromCloudPayload(state, next, null);
    }, { market: true });
    $('importJsonInput').value = '';
  };
  reader.readAsText(file);
}

/* ---- starter templates ----------------------------------------------------------- */

const PRESETS = {
  student: { balance: 3500000, income: 2500000, habit: 45000, wage: 25000, floorPct: 0.4 },
  firstjob: { balance: 12500000, income: 9000000, habit: 75000, wage: 65000, floorPct: 0.5 },
  freelance: { balance: 8000000, income: 7000000, habit: 60000, wage: 60000, floorPct: 0.6 },
};

/* ========================================================================== */
/* Account & sync                                                              */
/* ========================================================================== */
/*
 * Financial data is kept in memory while the app is open and stored only in the
 * signed-in user's account row. This device keeps just the sign-in session and a
 * few display prefs. Pushes are held until the account copy has loaded, so default
 * data can never overwrite it.
 */

const SIGN_IN_PROMPT = 'Sign in to access and save your portfolio';
const REMINDER_GAP_MS = 120000;
let cloudMsg = { text: '', kind: '' };
let cloudBusy = false;
let cloudLoading = false;
let accountLoaded = false;
let loadRetryTimer = 0;
let pushRetryTimer = 0;
let reminderTimer = 0;
let lastReminderAt = 0;
let lastDataFp = '';
let unsavedSignedOut = false;

function cloudSetMessage(text, kind = '', sync = false) {
  cloudMsg = { text: text || '', kind, sync };
  renderCloudMessage();
}

function renderCloudMessage() {
  const signedIn = !!SupabaseSync.getSession();
  const el = $('cloudAuthMessage');
  el.textContent = cloudMsg.text || (signedIn ? '' : SIGN_IN_PROMPT);
  el.className = `cloud-message${cloudMsg.kind ? ` ${cloudMsg.kind}` : ''}`;
}

/** Fingerprint of the user's data (display prefs and sync bookkeeping excluded). */
function dataFingerprint() {
  const u = { ...us() };
  ['theme', 'currency', 'privacyMask', 'investTourSeen', 'starterSeen', 'lastCloudSyncAt'].forEach((k) => { delete u[k]; });
  return JSON.stringify([state.transactions, state.wishlist, state.subscriptions, state.investmentTrades, u]);
}

function noteDataChange() {
  const fp = dataFingerprint();
  if (fp === lastDataFp) return;
  lastDataFp = fp;
  if (SupabaseSync.getSession()) return; // the account push is already queued by persistState
  unsavedSignedOut = true;
  if (Date.now() - lastReminderAt < REMINDER_GAP_MS) return;
  clearTimeout(reminderTimer);
  reminderTimer = setTimeout(() => {
    if (SupabaseSync.getSession()) return;
    lastReminderAt = Date.now();
    toast('Sign in so your changes are saved to your account', null, 5000);
  }, 4400);
}

function pillState() {
  const st = SupabaseSync.getStatus();
  if (!st.signedIn) return { key: 'out', label: 'Sign In', state: 'Signed out' };
  if (st.status === 'error') return { key: 'error', label: 'Sync Error', state: 'Sync Error' };
  if (st.status === 'syncing' || cloudLoading || !accountLoaded || SupabaseSync.isDirty()) {
    const offline = typeof navigator !== 'undefined' && navigator.onLine === false;
    return offline ? { key: 'error', label: 'Offline', state: 'Offline, will save when you reconnect' } : { key: 'syncing', label: 'Saving...', state: 'Saving...' };
  }
  return { key: 'synced', label: 'Synced', state: 'Synced' };
}

/** Data & Backup banner: only claims "saved" when the account really has the latest data. */
function renderStorageBanner(ps, signedIn) {
  const sb = $('storageStatus');
  const saved = signedIn && ps.key === 'synced';
  sb.className = `storage-banner${saved ? '' : ' warn'}`;
  sb.textContent = !signedIn
    ? 'Sign in to save your portfolio. Until then, changes only last while this page stays open.'
    : saved
      ? '✅ Your portfolio is saved to your account.'
      : ps.key === 'error'
        ? '⚠️ Your latest changes are not saved to your account yet. See the account message below.'
        : 'Saving your portfolio to your account…';
}

function renderCloud() {
  const st = SupabaseSync.getStatus();
  const ps = pillState();
  renderStorageBanner(ps, st.signedIn);
  const pill = $('cloudSyncStatusPill');
  pill.setAttribute('data-state', ps.key);
  pill.setAttribute('aria-label', st.signedIn ? `Account sync: ${ps.label}. Open account settings` : 'Sign in. Open account settings');
  pill.title = st.signedIn ? ps.state : 'Sign in to save your portfolio';
  $('cloudSyncPillLabel').textContent = tr(ps.label);

  $('cloudAuthForm').hidden = st.signedIn;
  $('cloudAccountPanel').hidden = !st.signedIn;
  if (st.signedIn) {
    $('cloudUserEmail').textContent = tr(st.email || 'Signed in');
    $('cloudSyncStateLabel').textContent = tr(ps.label);
  }
  renderCloudMessage();
}

/** Replace the in-memory data with the account copy (Undo restores what was on screen). */
function applyCloudPayload(payload, updatedAt, label) {
  const snap = JSON.stringify(state);
  state = hydrateFromCloudPayload(state, payload, updatedAt);
  ui.splitDraft = { ...us().splitBps };
  refreshMarket();
  lastDataFp = dataFingerprint();
  unsavedSignedOut = false;
  save();
  SupabaseSync.markSynced(updatedAt);
  renderAll();
  if (label) toast(label, snap, 6000);
}

function scheduleLoadRetry() {
  clearTimeout(loadRetryTimer);
  loadRetryTimer = setTimeout(() => {
    if (SupabaseSync.getSession() && !accountLoaded && !cloudLoading) loadAccountData('boot');
  }, 12000);
}

/**
 * Load the signed-in user's data. mode 'signin' offers Undo when it replaces what was on screen.
 * Pushes stay held until this finishes; if the account has no data yet, the current
 * in-memory data (including a pre-account local save) becomes its first copy.
 */
async function loadAccountData(mode) {
  if (cloudLoading) return;
  cloudLoading = true;
  SupabaseSync.holdPush(true);
  renderCloud();
  try {
    const res = await SupabaseSync.pullCloudState();
    if (!res.ok) {
      cloudSetMessage(`Couldn't load your account data. ${res.error}`, 'err', true);
      if (mode === 'signin') toast(res.error, null, 5000);
      scheduleLoadRetry();
      return;
    }
    if (res.payload) {
      applyCloudPayload(res.payload, res.updated_at, mode === 'signin' ? 'Loaded your saved portfolio ☁️ (Undo to keep what you had)' : null);
      clearLegacyLocalData();
      accountLoaded = true;
      cloudSetMessage('');
      return;
    }
    SupabaseSync.holdPush(false);
    const pushed = await SupabaseSync.pushCloudState(state);
    if (!pushed.ok) {
      SupabaseSync.holdPush(true);
      cloudSetMessage(`Couldn't save to your account. ${pushed.error}`, 'err', true);
      scheduleLoadRetry();
      return;
    }
    clearLegacyLocalData();
    unsavedSignedOut = false;
    accountLoaded = true;
    cloudSetMessage('');
    toast('Account ready. Your portfolio is saved ☁️', null, 3200);
  } finally {
    if (accountLoaded) SupabaseSync.holdPush(false);
    cloudLoading = false;
    renderCloud();
  }
}

async function cloudAuth(kind) {
  if (cloudBusy) return;
  cloudBusy = true;
  const email = $('cloudEmailInput').value.trim();
  const password = $('cloudPasswordInput').value;
  $('cloudSignInBtn').disabled = true;
  $('cloudSignUpBtn').disabled = true;
  cloudSetMessage(kind === 'signup' ? 'Creating your account…' : 'Signing in…');
  try {
    const res = kind === 'signup' ? await SupabaseSync.signUpWithEmail(email, password) : await SupabaseSync.signInWithEmail(email, password);
    if (!res.ok) {
      cloudSetMessage(res.error || 'Something went wrong. Please try again.', 'err');
      toast(res.error || 'Something went wrong. Please try again.', null, 5000);
      return;
    }
    $('cloudPasswordInput').value = '';
    if (res.needsConfirmation) {
      cloudSetMessage('Account created. Check your email to confirm it, then tap Sign In.', 'ok');
      return;
    }
    cloudSetMessage('');
    accountLoaded = false;
    SupabaseSync.holdPush(true);
    renderCloud();
    toast(`Signed in as ${res.user.email || 'your account'}`, null, 2500);
    await loadAccountData('signin');
  } finally {
    cloudBusy = false;
    $('cloudSignInBtn').disabled = false;
    $('cloudSignUpBtn').disabled = false;
    renderCloud();
  }
}

async function cloudSignOut() {
  clearTimeout(loadRetryTimer);
  clearTimeout(pushRetryTimer);
  pushRetryTimer = 0;
  if (SupabaseSync.getSession() && accountLoaded && SupabaseSync.isDirty()) await SupabaseSync.pushCloudState(state); // last save, best effort
  await SupabaseSync.signOutCloud();
  accountLoaded = false;
  cloudLoading = false;
  undoSnapshot = null;
  state = getBlankState(state); // different accounts must never mix data
  ui.splitDraft = { ...us().splitBps };
  ui.editTxId = null;
  ui.editWishId = null;
  clearLegacyLocalData();
  refreshMarket();
  lastDataFp = dataFingerprint();
  unsavedSignedOut = false;
  save();
  cloudMsg = { text: '', kind: '' };
  renderAll();
  toast('Signed out', null, 3000);
}

function bindCloud() {
  SupabaseSync.onStatus((st) => {
    if (st.signedIn && st.status === 'synced' && st.lastSyncAt) us().lastCloudSyncAt = st.lastSyncAt;
    // Surface Supabase's own error text (token vs table/RLS) and clear it once syncing works again
    if (st.signedIn && st.status === 'error' && st.message) cloudSetMessage(`Couldn't save to your account. ${st.message}`, 'err', true);
    else if (st.signedIn && st.status === 'synced' && cloudMsg.sync) cloudSetMessage('');
    if (st.signedIn && st.status === 'error' && accountLoaded && !pushRetryTimer) {
      pushRetryTimer = setTimeout(() => {
        pushRetryTimer = 0;
        if (SupabaseSync.getSession() && SupabaseSync.isDirty()) SupabaseSync.pushCloudState(state);
      }, 15000);
    }
    renderCloud();
  });

  $('cloudSignInBtn').addEventListener('click', () => cloudAuth('signin'));
  $('cloudSignUpBtn').addEventListener('click', () => cloudAuth('signup'));
  $('cloudPasswordInput').addEventListener('keydown', (e) => { if (e.key === 'Enter') cloudAuth('signin'); });
  $('cloudSignOutBtn').addEventListener('click', cloudSignOut);

  window.addEventListener('online', () => {
    if (!SupabaseSync.getSession()) return;
    if (!accountLoaded) loadAccountData('boot');
    else if (SupabaseSync.isDirty()) SupabaseSync.pushCloudState(state);
    renderCloud();
  });
  window.addEventListener('offline', renderCloud);
  window.addEventListener('beforeunload', (e) => {
    const unsaved = SupabaseSync.getSession() ? (SupabaseSync.isDirty() || !accountLoaded) : unsavedSignedOut;
    if (!unsaved) return undefined;
    e.preventDefault();
    e.returnValue = '';
    return '';
  });
}

function applyStarter() {
  const balance = Math.max(0, parseAmt($('simBalanceInput').value));
  const income = Math.max(0, parseAmt($('simIncomeInput').value));
  const habit = Math.max(0, parseAmt($('simHabitInput').value));
  if (!balance && !income) { toast('Enter a balance or income first'); return; }

  const today = todayISO();
  const txs = [];
  for (let i = 14; i >= 1; i--) {
    if (i % 7 === 0) continue; // one spend-free day a week
    const date = addDaysISO(today, -i);
    const wiggle = 0.75 + ((i * 37) % 10) / 20;
    txs.push({ id: genId('tx'), date, title: 'Lunch & Transport', amount: Math.max(1000, Math.round((habit * 0.6 * wiggle) / 500) * 500), type: 'expense', category: 'Needs', valueTag: null });
    if (i % 2 === 0) {
      txs.push({ id: genId('tx'), date, title: 'Coffee & Snacks', amount: Math.max(1000, Math.round((habit * 0.4 * wiggle) / 500) * 500), type: 'expense', category: 'Wants', valueTag: null });
    }
  }
  const dom = us().paydayDom;
  const [y, m, d] = today.split('-').map(Number);
  let pay = new Date(y, m - 1, Math.min(dom, daysInMonthOf(y, m)));
  if (pay.getDate() > d && pay.getMonth() === m - 1) {
    const py = m === 1 ? y - 1 : y;
    const pm = m === 1 ? 12 : m - 1;
    pay = new Date(py, pm - 1, Math.min(dom, daysInMonthOf(py, pm)));
  }
  const sinceIso = `${pay.getFullYear()}-${String(pay.getMonth() + 1).padStart(2, '0')}-${String(pay.getDate()).padStart(2, '0')}`;
  const since = diffDaysISO(sinceIso, today);
  if (income > 0 && since >= 0 && since <= 14) {
    txs.push({ id: genId('tx'), date: sinceIso, title: 'Monthly Income', amount: income, type: 'income', category: 'Income', valueTag: null });
  }
  const preset = PRESETS[ui.starterPreset] || PRESETS.firstjob;
  commit('Starter timeline loaded', () => {
    state.transactions = txs;
    const u = us();
    u.liquidBalance = balance;
    u.monthlyIncome = income;
    u.hourlyWage = preset.wage;
    u.lockedFloor = Math.min(Math.round((income * preset.floorPct) / 50000) * 50000, Math.round(balance * 0.9));
    u.targetGoal = { dayOffset: 24, targetBalance: balance };
    u.noSpendDates = [];
    u.starterSeen = true;
  });
  closeModal('simStarterModal');
}

/* ========================================================================== */
/* Event binding                                                               */
/* ========================================================================== */

function bindHeaderAndTabs() {
  $$('.dock-tab').forEach((b) => b.addEventListener('click', () => setTab(b.dataset.tab)));
  $('langToggleBtn').addEventListener('click', () => setLanguage(LANG === 'id' ? 'en' : 'id'));
  $('currencyToggleBtn').addEventListener('click', () => setCurrency(ccy() === 'IDR' ? 'USD' : 'IDR'));
  $('themeToggleBtn').addEventListener('click', () => setTheme(us().theme === 'light' ? 'dark' : 'light'));
  $('privacyToggleBtn').addEventListener('click', () => commit(null, () => { us().privacyMask = !us().privacyMask; }));
  $('openSettingsBtn').addEventListener('click', () => { fillSettings(); openModal('settingsModal', false); });
  $('cloudSyncStatusPill').addEventListener('click', () => {
    fillSettings();
    openModal('settingsModal', false);
    const card = $('cloudSyncCard');
    if (card && typeof card.scrollIntoView === 'function') card.scrollIntoView({ block: 'center' });
    if (!SupabaseSync.getSession()) $('cloudEmailInput').focus();
  });

  $('toastUndoBtn').addEventListener('click', undo);

  $$('[data-close-modal]').forEach((b) => b.addEventListener('click', () => closeModal(b.dataset.closeModal)));
  $$('.modal-backdrop').forEach((m) => m.addEventListener('mousedown', (e) => { if (e.target === m) closeModal(m.id); }));
  document.addEventListener('keydown', (e) => {
    if (e.key !== 'Escape' || tour.active) return;
    if (!$('infoPopover').hidden) { closeInfo(); return; }
    const open = anyModalOpen();
    if (open.length) closeModal(open[open.length - 1].id);
  });
  document.addEventListener('click', (e) => {
    const btn = e.target.closest && e.target.closest('.info-btn');
    if (btn) { openInfo(btn); return; }
    if (!$('infoPopover').hidden && !e.target.closest('#infoPopover')) closeInfo();
  });
  $('infoPopoverClose').addEventListener('click', closeInfo);

  document.addEventListener('visibilitychange', () => {
    if (document.visibilityState === 'visible' && lastRenderedDay && lastRenderedDay !== todayISO()) {
      state = normalizeState(state);
      refreshMarket();
      renderAll();
    }
  });
}

function bindTimeline() {
  /* hero */
  $('viewLiquidBtn').addEventListener('click', () => commit(null, () => { us().timelineViewMode = 'liquid'; }));
  $('viewNetWorthBtn').addEventListener('click', () => commit(null, () => { us().timelineViewMode = 'networth'; }));
  $('openReconcileBtn').addEventListener('click', () => openBalanceModal('balance'));
  $('floorStatusBadge').addEventListener('click', () => openBalanceModal('floor'));
  $('saveBalanceModalBtn').addEventListener('click', () => {
    const v = Math.max(0, parseAmt($('balanceModalInput').value));
    const floor = ui.balanceMode === 'floor';
    commit(floor ? 'Protected floor updated' : 'Balance updated', () => {
      if (floor) us().lockedFloor = v; else us().liquidBalance = v;
    });
    closeModal('balanceModal');
  });
  $('balanceModalInput').addEventListener('keydown', (e) => { if (e.key === 'Enter') $('saveBalanceModalBtn').click(); });

  /* chart controls */
  $$('.horizon-btn').forEach((b) => b.addEventListener('click', () => {
    const h = Number(b.dataset.horizon);
    commit(null, () => { us().horizonDays = h; });
  }));
  $('targetPinCalloutBtn').addEventListener('click', openGoalModal);
  $('timelinePortfolioStatusPill').addEventListener('click', () => setTab('invest'));
  $('togglePinLockBtn').addEventListener('click', () => commit(null, () => { us().pinLocked = !us().pinLocked; }));
  $('saveGoalPinBtn').addEventListener('click', () => {
    const target = Math.max(0, parseAmt($('goalPinAmountInput').value));
    const day = clamp(Math.round(numOr($('goalPinDayInput').value, 24)), 3, 90);
    commit('Goal Pin updated', () => {
      us().targetGoal = { dayOffset: day, targetBalance: target };
      const needed = [30, 60, 90].find((x) => x >= day) || 90;
      if (needed > us().horizonDays) us().horizonDays = needed;
    });
    closeModal('goalPinModal');
  });
  $('ghostToggleBtn').addEventListener('click', () => commit(null, () => { us().ghostEnabled = !us().ghostEnabled; }));

  const stress = $('stressSlider');
  const readStress = () => ({
    pct: clamp(numOr(stress.value, 0), -100, 1e7),
    targetId: $('stressTargetSelect').value || 'all',
    startDate: $('stressStartInput').value || '',
    endDate: $('stressEndInput').value || '',
  });
  stress.addEventListener('input', () => {
    preview.subStress = readStress();
    schedule('timeline', renderPreviewFrame);
  });
  const commitStress = () => {
    const v = readStress();
    preview.subStress = undefined;
    if (v.endDate && v.startDate && v.endDate < v.startDate) { toast('End date must be on/after the start date'); v.endDate = ''; }
    commit(null, () => { us().subStress = v; });
  };
  stress.addEventListener('change', commitStress);
  ['stressTargetSelect', 'stressStartInput', 'stressEndInput'].forEach((id) => $(id).addEventListener('change', commitStress));
  $('stressClearBtn').addEventListener('click', () => {
    preview.subStress = undefined;
    commit(null, () => { us().subStress = { pct: 0, targetId: 'all', startDate: '', endDate: '' }; });
  });

  bindChart();

  /* logger */
  $('typeExpenseBtn').addEventListener('click', () => { ui.txType = 'expense'; updateLoggerPreview(); });
  $('typeIncomeBtn').addEventListener('click', () => { ui.txType = 'income'; updateLoggerPreview(); });
  $('quickDatePillBtn').addEventListener('click', () => {
    const d = $('datePickerDrawer');
    d.classList.toggle('open');
    $('quickDatePillBtn').setAttribute('aria-expanded', String(d.classList.contains('open')));
  });
  $('customTxDateInput').max = todayISO();
  $('customTxDateInput').addEventListener('change', (e) => {
    const v = e.target.value;
    if (v) ui.txDateISO = v > todayISO() ? todayISO() : v;
    updateLoggerPreview();
  });
  $$('#datePickerDrawer [data-day-offset]').forEach((b) => b.addEventListener('click', () => {
    ui.txDateISO = addDaysISO(todayISO(), Number(b.dataset.dayOffset));
    updateLoggerPreview();
  }));
  $('loggerAmountInput').addEventListener('input', updateLoggerPreview);
  $('loggerAmountInput').addEventListener('keydown', (e) => { if (e.key === 'Enter') commitLogger(); });
  $$('.math-helper-bar [data-insert]').forEach((b) => b.addEventListener('click', () => {
    const input = $('loggerAmountInput');
    input.value += b.dataset.insert;
    input.focus();
    updateLoggerPreview();
  }));
  $('clearAmountChip').addEventListener('click', () => { $('loggerAmountInput').value = ''; updateLoggerPreview(); $('loggerAmountInput').focus(); });
  $('commitLogBtn').addEventListener('click', commitLogger);

  $('habitChipsRow').addEventListener('click', (e) => {
    const del = e.target.closest('[data-del-habit]');
    if (del) {
      e.stopPropagation();
      const id = del.dataset.delHabit;
      commit('Habit removed', () => { us().customHabits = us().customHabits.filter((h) => h.id !== id); });
      return;
    }
    if (e.target.closest('#addHabitChipBtn')) {
      const amount = parseAmt($('loggerAmountInput').value);
      const label = $('loggerTitleInput').value.trim();
      if (!(amount > 0) || !label) { toast('Fill in a title and amount first, then tap + Habit'); return; }
      commit('Habit chip saved', () => {
        us().customHabits.push({ id: genId('h'), label, amount, category: ui.txType === 'income' ? 'Income' : $('loggerCategorySelect').value, type: ui.txType });
      });
      return;
    }
    const chip = e.target.closest('.habit-chip[data-title]');
    if (chip) {
      logEntry({ title: chip.dataset.title, amount: Number(chip.dataset.amt), category: chip.dataset.cat, type: chip.dataset.type, date: ui.txDateISO });
    }
  });

  /* payday modal */
  $('confirmPaydayBtn').addEventListener('click', () => {
    const raise = $('paydayLockFloorCheck').checked;
    const savings = ui.pendingPaydaySavings || 0;
    if (raise && savings > 0) commit('Floor raised by savings share', () => { us().lockedFloor += savings; });
    closeModal('paydayModal');
  });

  /* rhythm */
  $('claimNoSpendBtn').addEventListener('click', () => {
    const t = todayISO();
    const spentToday = expenseByDate()[t] || 0;
    if (spentToday > 0) { toast('You already spent today'); return; }
    if (us().noSpendDates.includes(t)) { toast('Already claimed today'); return; }
    commit('No-spend day claimed +25 XP', () => {
      us().noSpendDates.push(t);
      us().lastNoSpendDate = t;
      us().xp += 25;
      us().streakDays += 1;
    });
  });
  $('rhythmStrip').addEventListener('click', (e) => {
    const b = e.target.closest('.rhythm-day');
    if (!b || !b.dataset.iso) return;
    const iso = b.dataset.iso;
    if (iso > todayISO()) { toast(`${formatShortDate(iso)} is still ahead`); return; }
    const spent = expenseByDate()[iso] || 0;
    toast(spent > 0 ? `${formatShortDate(iso)}: spent ${money(spent)}` : `${formatShortDate(iso)}: no spending logged`);
  });

  /* activity */
  $('activityFilterPills').addEventListener('click', (e) => {
    const b = e.target.closest('.filter-pill');
    if (!b) return;
    ui.filter = b.dataset.filter;
    ui.activityLimit = ACTIVITY_PAGE;
    renderActivity();
  });
  $('activityListContainer').addEventListener('click', (e) => {
    if (e.target.closest('#loadMoreActivityBtn')) { ui.activityLimit += ACTIVITY_PAGE; renderActivity(); return; }
    const vc = e.target.closest('.vc-btn');
    if (vc) {
      e.stopPropagation();
      const { id, vc: tag } = vc.dataset;
      commit(null, () => {
        const tx = state.transactions.find((t) => t.id === id);
        if (tx) tx.valueTag = tx.valueTag === tag ? null : tag;
      });
      return;
    }
    const item = e.target.closest('.list-item[data-tx]');
    if (item) openEditTx(item.dataset.tx);
  });

  $('saveEditTxBtn').addEventListener('click', () => {
    const tx = state.transactions.find((t) => t.id === ui.editTxId);
    if (!tx) { closeModal('editTxModal'); return; }
    const amount = Math.abs(parseAmt($('editTxAmountInput').value));
    if (!(amount > 0)) { toast('Enter a valid amount'); return; }
    const cat = $('editTxCatSelect').value;
    const dateIn = $('editTxDateInput').value;
    commit('Entry updated', () => {
      us().liquidBalance -= txEffect(tx);
      tx.title = $('editTxTitleInput').value.trim() || tx.title;
      tx.amount = amount;
      tx.type = cat === 'Income' ? 'income' : 'expense';
      tx.category = cat;
      if (cat === 'Income') tx.valueTag = null;
      if (dateIn) tx.date = dateIn > todayISO() ? todayISO() : dateIn;
      us().liquidBalance += txEffect(tx);
    });
    closeModal('editTxModal');
  });
  $('deleteTxBtn').addEventListener('click', () => {
    const tx = state.transactions.find((t) => t.id === ui.editTxId);
    if (tx) {
      commit('Entry deleted', () => {
        us().liquidBalance -= txEffect(tx);
        state.transactions = state.transactions.filter((t) => t.id !== tx.id);
      });
    }
    closeModal('editTxModal');
  });

  $('toggleInsightsBtn').addEventListener('click', () => {
    const grid = $('insightsGrid');
    const open = !grid.classList.contains('open');
    grid.classList.toggle('open', open);
    $('toggleInsightsBtn').setAttribute('aria-expanded', String(open));
    $('insightsChevron').textContent = open ? '▴' : '▾';
  });
}

function bindInvest() {
  $('refreshQuotesBtn').addEventListener('click', async () => {
    const btn = $('refreshQuotesBtn');
    btn.disabled = true;
    btn.textContent = tr('Refreshing…');
    try {
      await syncMarketQuotes();
    } finally {
      btn.disabled = false;
      btn.textContent = tr('↻ Refresh Quotes');
    }
  });
  $('tradeBuyBtn').addEventListener('click', () => { ui.tradeSide = 'BUY'; renderTradePreview(); });
  $('tradeSellBtn').addEventListener('click', () => { ui.tradeSide = 'SELL'; renderTradePreview(); });
  $('tradeInput').addEventListener('input', renderTradePreview);
  $('tradeFeeInput').addEventListener('input', renderTradePreview);
  $('tradeCashCheck').addEventListener('change', renderTradePreview);
  $('tradeInput').addEventListener('keydown', (e) => { if (e.key === 'Enter') commitTrade(); });
  $('tradeDateInput').max = todayISO();
  $('tradeDateInput').value = todayISO();
  $('tradeCommitBtn').addEventListener('click', commitTrade);
  $('tradeTickerChips').addEventListener('click', (e) => {
    const b = e.target.closest('[data-ticker]');
    if (!b) return;
    const t = b.dataset.ticker;
    const existing = /^\s*([\d.,]+)/.exec($('tradeInput').value);
    const qty = existing ? existing[1] : '1';
    $('tradeInput').value = `${qty}${t === 'BBCA.JK' ? ' lot' : ''} ${t}`;
    renderTradePreview();
    $('tradeInput').focus();
  });

  /* Model Workbench: transient on input, commit on release */
  const sliders = [
    ['sliderResponsiveness', 'responsiveness'],
    ['sliderHorizonBias', 'horizonBias'],
    ['sliderTurbulence', 'turbulenceFilter'],
  ];
  for (const [id, key] of sliders) {
    const el = $(id);
    el.addEventListener('input', () => {
      previewCfg = { ...(previewCfg || us().predictorConfig), [key]: Number(el.value) };
      schedule('model', () => {
        previewMarket = buildMarket(previewCfg);
        recompute();
        renderInvest();
        renderHero();
        renderChart();
      });
    });
    el.addEventListener('change', () => {
      const cfg = { ...(previewCfg || us().predictorConfig), [key]: Number(el.value) };
      previewCfg = null;
      commit(null, () => { us().predictorConfig = cfg; }, { market: true });
    });
  }
  $('resetModelBtn').addEventListener('click', () => {
    previewCfg = null;
    commit('Model reset to defaults', () => { us().predictorConfig = { ...DEFAULT_MODEL }; }, { market: true });
  });

  $('modelPresetPills').addEventListener('click', (e) => {
    const b = e.target.closest('[data-preset]');
    if (!b || !MODEL_PRESETS[b.dataset.preset]) return;
    previewCfg = null;
    commit(`Preset: ${b.textContent}`, () => { us().predictorConfig = { ...MODEL_PRESETS[b.dataset.preset] }; }, { market: true });
  });

  $('techTickerPills').addEventListener('click', (e) => {
    const b = e.target.closest('[data-tech-ticker]');
    if (!b) return;
    ui.techTicker = b.dataset.techTicker;
    ui.techScrubIdx = null;
    renderTechTerminal();
  });
  $('techTimeframePills').addEventListener('click', (e) => {
    const b = e.target.closest('[data-tf]');
    if (!b) return;
    ui.techTf = Number(b.dataset.tf) || 66;
    ui.techScrubIdx = null;
    renderTechTerminal();
  });
  const scrubTech = (e) => {
    const stage = $('techPriceStage');
    const rect = stage.getBoundingClientRect();
    const m = previewMarket || market;
    const entry = m[ui.techTicker];
    const len = Math.min(entryClosesIDR(entry).length, ui.techTf);
    if (!rect.width || len < 2) return;
    const ratio = ((e.clientX - rect.left) / rect.width) * 380;
    const totalSlots = len + 90;
    const idx = Math.round(((ratio - 46) / (380 - 46 - 12)) * (totalSlots - 1));
    ui.techScrubIdx = clamp(idx, 0, len - 1);
    renderTechTerminal();
  };
  $('techPriceStage').addEventListener('pointerdown', scrubTech);
  $('techPriceStage').addEventListener('pointermove', (e) => { if (e.buttons || e.pointerType === 'mouse') scrubTech(e); });
  $('techPriceStage').addEventListener('pointerleave', () => { ui.techScrubIdx = null; renderTechTerminal(); });

  $('raceTimeframePills').addEventListener('click', (e) => {
    const b = e.target.closest('[data-rtf]');
    if (!b) return;
    ui.raceTf = Number(b.dataset.rtf) || 66;
    ui.raceScrubIdx = null;
    renderRelativeRace();
  });
  const scrubRace = (e) => {
    const stage = $('raceStage');
    const rect = stage.getBoundingClientRect();
    if (!rect.width) return;
    const ratio = ((e.clientX - rect.left) / rect.width) * 380;
    const frac = clamp((ratio - 44) / (380 - 44 - 12), 0, 1);
    ui.raceScrubIdx = Math.round(frac * (ui.raceTf - 1));
    renderRelativeRace();
  };
  $('raceStage').addEventListener('pointerdown', scrubRace);
  $('raceStage').addEventListener('pointermove', (e) => { if (e.buttons || e.pointerType === 'mouse') scrubRace(e); });
  $('raceStage').addEventListener('pointerleave', () => { ui.raceScrubIdx = null; renderRelativeRace(); });

  /* holdings */
  const host = $('holdingsContainer');
  host.addEventListener('click', (e) => {
    const sw = e.target.closest('[data-field="includeSwitch"]');
    if (!sw) return;
    const t = sw.dataset.ticker;
    commit(null, () => {
      const pref = us().assetPrefs[t] || { targetAllocBps: 0, includeInTimeline: true };
      pref.includeInTimeline = pref.includeInTimeline === false;
      us().assetPrefs[t] = pref;
    });
  });
  host.addEventListener('change', (e) => {
    const input = e.target.closest('[data-field="targetInput"]');
    if (!input) return;
    const t = input.dataset.ticker;
    const bps = clamp(Math.round(numOr(input.value, 0) * 100), 0, 10000);
    commit(null, () => {
      const pref = us().assetPrefs[t] || { targetAllocBps: 0, includeInTimeline: true };
      pref.targetAllocBps = bps;
      us().assetPrefs[t] = pref;
    });
    const total = Object.values(us().assetPrefs).reduce((a, p) => a + (p.targetAllocBps || 0), 0);
    if (total !== 10000) toast(`Targets total ${bpsText(total)} — aim for 100%`, null, 3200);
  });
}

function bindPlan() {
  /* daily cap */
  $('capAutoBtn').addEventListener('click', () => commit(null, () => { us().dailyCapConfig.mode = 'auto'; }));
  $('capCustomBtn').addEventListener('click', () => commit(null, () => {
    const c = us().dailyCapConfig;
    c.mode = 'capped';
    if (!(c.customDailyCapIDR > 0)) c.customDailyCapIDR = Math.max(25000, Math.round(derived.tl.routineDailyBurn / 5000) * 5000);
  }));
  const commitCap = () => {
    const v = Math.max(0, parseAmt($('capCustomInput').value));
    commit(null, () => { us().dailyCapConfig.customDailyCapIDR = v; });
  };
  $('capCustomInput').addEventListener('change', commitCap);
  $('capCustomInput').addEventListener('keydown', (e) => { if (e.key === 'Enter') $('capCustomInput').blur(); });
  $('quotaChips').addEventListener('click', (e) => {
    const b = e.target.closest('.quota-chip');
    if (!b) return;
    const q = Number(b.dataset.quota);
    commit(null, () => { us().dailyCapConfig.weeklyNoSpendTarget = q; });
  });

  /* split studio */
  const keys = [['needs', 'Needs'], ['wants', 'Wants'], ['savings', 'Savings']];
  for (const [k, K] of keys) {
    const slider = $(`slider${K}Pct`);
    const input = $(`input${K}Pct`);
    slider.addEventListener('input', () => {
      ui.splitDraft[k] = clamp(Math.round(Number(slider.value) * 100), 0, 10000);
      ui.splitDirty = true;
      ui.splitLast = k;
      schedule('split', () => syncSplitUI(slider));
    });
    input.addEventListener('input', () => {
      const v = parseFloat(input.value);
      if (!Number.isFinite(v)) return;
      ui.splitDraft[k] = clamp(Math.round(v * 100), 0, 10000);
      ui.splitDirty = true;
      ui.splitLast = k;
      schedule('split', () => syncSplitUI(input));
    });
    input.addEventListener('blur', () => syncSplitUI());
  }
  $('autoBalanceSplitBtn').addEventListener('click', () => {
    // Priority protection: Needs > Wants > Savings
    const d = ui.splitDraft;
    let over = d.needs + d.wants + d.savings - 10000;
    if (over > 0) {
      const cutS = Math.min(d.savings, over); d.savings -= cutS; over -= cutS;
      const cutW = Math.min(d.wants, over); d.wants -= cutW; over -= cutW;
      if (over > 0) d.needs = Math.min(d.needs, 10000);
    } else if (over < 0) {
      d.savings += -over;
    }
    ui.splitDirty = true;
    syncSplitUI();
  });
  $('adaptSplitBtn').addEventListener('click', () => {
    const d = ui.splitDraft;
    const sum = d.needs + d.wants + d.savings;
    if (!(sum > 0) || sum === 10000) return;
    const keys = ['needs', 'wants', 'savings'];
    const pct = {};
    keys.forEach((k) => { pct[k] = Math.round((d[k] / sum) * 100); });
    const diff = 100 - keys.reduce((a, k) => a + pct[k], 0);
    if (diff !== 0) {
      const big = keys.reduce((a, k) => (pct[k] > pct[a] ? k : a), 'needs');
      pct[big] += diff;
    }
    keys.forEach((k) => { d[k] = pct[k] * 100; });
    ui.splitDirty = true;
    syncSplitUI();
  });
  $('applySplitBtn').addEventListener('click', () => {
    const d = ui.splitDraft;
    if (d.needs + d.wants + d.savings !== 10000) return;
    const next = { ...d };
    ui.splitDirty = false;
    commit('Capital split locked at 100.00%', () => { us().splitBps = next; });
  });

  /* wishlist */
  const wDays = $('wishDaysInput');
  const wDate = $('wishDateInput');
  wDate.min = todayISO();
  const syncWishFromDays = () => { wDate.value = addDaysISO(todayISO(), clamp(Math.round(numOr(wDays.value, 14)), 1, 365)); };
  syncWishFromDays();
  wDays.addEventListener('input', syncWishFromDays);
  wDate.addEventListener('change', () => {
    if (!wDate.value) return;
    const d = diffDaysISO(todayISO(), wDate.value);
    if (Number.isFinite(d) && d >= 1) wDays.value = d; else syncWishFromDays();
  });
  $('addWishBtn').addEventListener('click', () => {
    const name = $('wishNameInput').value.trim();
    const cost = parseAmt($('wishCostInput').value);
    if (!name || !(cost > 0)) { toast('Add a name and cost for the wish'); return; }
    const days = clamp(Math.round(numOr(wDays.value, 14)), 1, 365);
    commit('Wish added to the timeline', () => {
      state.wishlist.push({ id: genId('w'), name, cost, targetDays: days, targetDate: addDaysISO(todayISO(), days), enabled: true });
    });
    $('wishNameInput').value = '';
    $('wishCostInput').value = '';
  });
  $('wishlistContainer').addEventListener('click', (e) => {
    const tg = e.target.closest('[data-wish-toggle]');
    if (tg) {
      const id = tg.dataset.wishToggle;
      commit(null, () => { const w = state.wishlist.find((x) => x.id === id); if (w) w.enabled = !w.enabled; });
      return;
    }
    const ed = e.target.closest('[data-wish-edit]');
    if (ed) openEditWish(ed.dataset.wishEdit);
  });
  const eDays = $('editWishDaysInput');
  const eDate = $('editWishDateInput');
  eDays.addEventListener('input', () => { eDate.value = addDaysISO(todayISO(), clamp(Math.round(numOr(eDays.value, 1)), 1, 365)); });
  eDate.addEventListener('change', () => {
    const d = diffDaysISO(todayISO(), eDate.value);
    if (Number.isFinite(d) && d >= 1) eDays.value = d;
  });
  $('saveEditWishBtn').addEventListener('click', () => {
    const w = state.wishlist.find((x) => x.id === ui.editWishId);
    if (!w) { closeModal('editWishModal'); return; }
    const cost = parseAmt($('editWishCostInput').value);
    if (!(cost > 0)) { toast('Enter a valid cost'); return; }
    const date = eDate.value && eDate.value > todayISO() ? eDate.value : addDaysISO(todayISO(), clamp(Math.round(numOr(eDays.value, 1)), 1, 365));
    commit('Wishlist item updated', () => {
      w.name = $('editWishNameInput').value.trim() || w.name;
      w.cost = cost;
      w.targetDate = date;
      w.targetDays = diffDaysISO(todayISO(), date);
      delete w.expired;
    });
    closeModal('editWishModal');
  });
  $('deleteWishBtn').addEventListener('click', () => {
    const id = ui.editWishId;
    commit('Wish removed', () => { state.wishlist = state.wishlist.filter((x) => x.id !== id); });
    closeModal('editWishModal');
  });

  /* payday */
  const setDom = (v) => {
    const dom = clamp(Math.round(numOr(v, us().paydayDom)), 1, 31);
    commit(null, () => { us().paydayDom = dom; });
  };
  const setMode = (m) => commit(null, () => {
    us().paydayMode = m;
    if (m === 'interval' && !us().paydayAnchorISO) us().paydayAnchorISO = nextPaydayISO(todayISO(), us().paydayDom);
  });
  $('paydayModeDomBtn').addEventListener('click', () => setMode('dom'));
  $('paydayModeIntervalBtn').addEventListener('click', () => setMode('interval'));
  $('paydayIntervalInput').addEventListener('change', (e) => {
    const n = clamp(Math.round(numOr(e.target.value, us().paydayIntervalDays)), 1, 3650);
    commit(null, () => { us().paydayIntervalDays = n; });
  });
  $('paydayAnchorInput').addEventListener('change', (e) => {
    const v = /^\d{4}-\d{2}-\d{2}$/.test(e.target.value) ? e.target.value : '';
    commit(null, () => { us().paydayAnchorISO = v; });
  });
  $('paydayDomInput').addEventListener('change', (e) => setDom(e.target.value));
  $('paydayMinusBtn').addEventListener('click', () => setDom(us().paydayDom - 1));
  $('paydayPlusBtn').addEventListener('click', () => setDom(us().paydayDom + 1));
  $('monthlyIncomeInput').addEventListener('change', () => {
    const v = Math.max(0, parseAmt($('monthlyIncomeInput').value));
    commit(null, () => { us().monthlyIncome = v; });
  });
  $('monthlyIncomeInput').addEventListener('keydown', (e) => { if (e.key === 'Enter') $('monthlyIncomeInput').blur(); });

  /* recurring */
  $('addSubBtn').addEventListener('click', () => {
    const name = $('subNameInput').value.trim();
    const cost = parseAmt($('subCostInput').value);
    if (!name || !(cost > 0)) { toast('Add a name and monthly cost'); return; }
    const day = clamp(Math.round(numOr($('subDayInput').value, 1)), 1, 31);
    const kind = $('subKindSelect').value === 'bill' ? 'bill' : 'subscription';
    const dis = /^\d{4}-\d{2}-\d{2}$/.test($('subDisableInput').value) ? $('subDisableInput').value : '';
    commit(`${kind === 'bill' ? 'Bill' : 'Subscription'} added`, () => {
      state.subscriptions.push({ id: genId('s'), name, monthlyCost: cost, billingDay: day, active: true, kind, disabledFromDate: dis });
    });
    $('subNameInput').value = '';
    $('subCostInput').value = '';
    $('subDisableInput').value = '';
  });
  const recurringChange = (e) => {
    const inp = e.target.closest('[data-sub-disable]');
    if (!inp) return;
    const id = inp.dataset.subDisable;
    const v = /^\d{4}-\d{2}-\d{2}$/.test(inp.value) ? inp.value : '';
    commit(v ? 'Subscription will stop on that date' : 'Disable date cleared', () => { const s = state.subscriptions.find((x) => x.id === id); if (s) s.disabledFromDate = v; });
  };
  $('billsContainer').addEventListener('change', recurringChange);
  $('subscriptionsContainer').addEventListener('change', recurringChange);
  const recurringClick = (e) => {
    const tg = e.target.closest('[data-sub-toggle]');
    if (tg) {
      const id = tg.dataset.subToggle;
      commit(null, () => { const s = state.subscriptions.find((x) => x.id === id); if (s) s.active = !s.active; });
      return;
    }
    const del = e.target.closest('[data-sub-del]');
    if (del) {
      const id = del.dataset.subDel;
      commit('Removed', () => { state.subscriptions = state.subscriptions.filter((x) => x.id !== id); });
    }
  };
  $('billsContainer').addEventListener('click', recurringClick);
  $('subscriptionsContainer').addEventListener('click', recurringClick);
}

function bindSettings() {
  $('setThemeDarkBtn').addEventListener('click', () => setTheme('dark'));
  $('setThemeLightBtn').addEventListener('click', () => setTheme('light'));
  $('setLangEnBtn').addEventListener('click', () => setLanguage('en'));
  $('setLangIdBtn').addEventListener('click', () => setLanguage('id'));
  $('setCcyIdrBtn').addEventListener('click', () => setCurrency('IDR'));
  $('setCcyUsdBtn').addEventListener('click', () => setCurrency('USD'));
  $('fxRateInput').addEventListener('change', () => {
    const v = parsePriceNumber($('fxRateInput').value);
    if (!(v >= 100)) { toast('Enter a USD → IDR rate, e.g. 16.000'); fillSettings(); return; }
    commit('FX rate updated', () => { us().fxRateIDR = v; }, { market: true });
  });
  $('privacyMaskSwitch').addEventListener('click', () => commit(null, () => { us().privacyMask = !us().privacyMask; }));
  $('hourlyWageInput').addEventListener('change', () => {
    const v = Math.max(0, parseAmt($('hourlyWageInput').value));
    commit(null, () => { us().hourlyWage = v; });
  });
  $('openSimBtn').addEventListener('click', () => { closeModal('settingsModal'); openModal('simStarterModal', false); });

  $('exportJsonBtn').addEventListener('click', () => handleExport('json'));
  $('exportCsvBtn').addEventListener('click', () => handleExport('csv'));
  $('importJsonInput').addEventListener('change', (e) => importBackup(e.target.files && e.target.files[0]));

  $('clearAllDataBtn').addEventListener('click', async () => {
    const btn = $('clearAllDataBtn');
    if (!ui.clearArmed) {
      ui.clearArmed = true;
      btn.textContent = tr('Tap again to erase everything');
      setTimeout(() => { ui.clearArmed = false; btn.textContent = tr('Clear All Data (Start at Rp 0)'); }, 4000);
      return;
    }
    ui.clearArmed = false;
    btn.textContent = tr('Clear All Data (Start at Rp 0)');
    const syncNow = !!SupabaseSync.getSession() && accountLoaded;
    if (syncNow) SupabaseSync.skipNextAutoPush(); // the immediate push below replaces the debounced one
    commit('All data cleared. Starting at Rp 0', () => {
      state = getBlankState(state);
      ui.splitDraft = { ...us().splitBps };
      ui.editTxId = null;
      ui.editWishId = null;
    }, { market: true });
    closeModal('settingsModal');
    if (syncNow) {
      SupabaseSync.cancelDebounce();
      await SupabaseSync.pushCloudState(state); // clean empty state goes to the account right away
    }
  });

  $('resetDataBtn').addEventListener('click', () => {
    const btn = $('resetDataBtn');
    if (!ui.resetArmed) {
      ui.resetArmed = true;
      btn.textContent = tr('Tap again to confirm reset');
      setTimeout(() => { ui.resetArmed = false; btn.textContent = tr('Reset to Demo Data'); }, 4000);
      return;
    }
    ui.resetArmed = false;
    btn.textContent = tr('Reset to Demo Data');
    commit('Reset to demo data', () => {
      state = getDemoState(state);
    }, { market: true });
    closeModal('settingsModal');
  });

  /* starter templates */
  $$('.preset-card').forEach((b) => b.addEventListener('click', () => {
    const p = PRESETS[b.dataset.preset];
    if (!p) return;
    ui.starterPreset = b.dataset.preset;
    $$('.preset-card').forEach((x) => x.classList.toggle('active', x === b));
    $('simBalanceInput').value = editable(p.balance);
    $('simIncomeInput').value = editable(p.income);
    $('simHabitInput').value = editable(p.habit);
  }));
  $('applySimBtn').addEventListener('click', applyStarter);
}

/* ========================================================================== */
/* Invest & Lab spotlight tour (Phase 5)                                       */
/* ========================================================================== */

const TOUR_STEPS = [
  {
    target: () => $('portfolioHeroCard'),
    title: 'Portfolio Summary & Net Worth',
    body: 'This card adds up everything you hold: stocks and crypto at today’s prices, plus your profit or loss so far. Your invested holdings and your liquid cash together make up your Total Net Worth.',
    why: 'Investing moves money into assets, not out of your Protected Floor — the floor stays untouched, so a market dip never eats the cash you need to live.',
  },
  {
    target: () => $('techTerminalCard'),
    title: 'Asset Technical Terminal',
    body: 'Pick an asset and a timeframe to see its price chart. The dashed Avg Buy Cost line shows what you paid on average, so you can see at a glance if you are in profit. Drag or tap the chart to scrub a crosshair across any day.',
    why: 'Seeing price next to your own cost keeps decisions grounded in facts, not feelings.',
  },
  {
    target: () => $('techPriceSvg'),
    title: 'EMA 7 & EMA 21 Trend Signals',
    body: 'EMA is a moving average that weights recent days more. The fast line (7-day) reacts quickly; the slow line (21-day) shows the bigger trend. When fast crosses above slow, momentum is Bullish; when it crosses below, it is Bearish.',
    why: 'Crossovers are an early, simple hint that a trend may be turning — not a guarantee, just a signal to pay attention.',
  },
  {
    target: () => $('techVolSvg'),
    title: '20-Day Rolling Volatility',
    body: 'Volatility (σ, annualized) measures how wildly the price has been swinging over the last 20 days. When it crosses the dashed threshold, the app flags a High-Volatility regime and holds back its trend call.',
    why: 'A turbulent market makes any forecast less trustworthy, so a warning here tells you to size positions carefully.',
  },
  {
    target: () => $('modelWorkbenchCard'),
    title: '90-Day Forecast Cone & Model Workbench',
    body: 'The shaded fan on the price chart projects 90 days ahead: drift (the expected trend) sets its direction and volatility sets its width, shown as a ±1σ confidence range. Try the Conservative, Balanced or Momentum presets to test different market assumptions.',
    why: 'The cone shows a range of plausible futures rather than one false-precision number — a wider fan means more uncertainty.',
  },
  {
    target: () => $('relativeRaceCard'),
    title: 'Relative Return Race',
    body: 'Every asset starts at 0% on the same day, and the lines show % growth from that baseline. A Rp 10,000 stock and a Rp 1 billion coin become directly comparable.',
    why: 'Raw prices say nothing about performance; normalized returns show which asset actually grew more.',
  },
  {
    target: () => {
      const bar = $('allocationDriftBar');
      return bar && bar.style.display !== 'none' ? bar : $('holdingsSection');
    },
    title: 'Allocation & Holdings Sparklines',
    body: 'Actual weight is what each asset is worth in your portfolio now; Target is the share you want. The gap is your drift. Each holding also shows a 30-day history sparkline followed by a 30-day forecast sparkline.',
    why: 'Drift tells you when to rebalance, and sparklines give a quick read of each asset’s recent path and outlook.',
  },
];

const tour = { active: false, index: 0, prevFocus: null, autoTimer: null, bound: false, cache: null };

function tourViewport() {
  const de = document.documentElement || {};
  return {
    w: window.innerWidth || de.clientWidth || 380,
    h: window.innerHeight || de.clientHeight || 700,
  };
}

const pageScrollY = () => window.pageYOffset || window.scrollY || 0;

/**
 * Bounds are measured once per step (document coordinates) and cached; scrolling only does
 * arithmetic (no getBoundingClientRect / offsetHeight = no forced layout). Resize or a new
 * step invalidates the cache.
 */
function measureTour() {
  const step = TOUR_STEPS[tour.index];
  const el = step.target();
  const { w: vw, h: vh } = tourViewport();
  let rect = null;
  if (el && el.getBoundingClientRect) {
    const r = el.getBoundingClientRect();
    rect = { top: r.top + pageScrollY(), left: r.left, width: r.width, height: r.height };
  }
  tour.cache = { rect, vw, vh, cardH: $('tourCard').offsetHeight || 260 };
}

function positionTour() {
  if (!tour.active) return;
  if (!tour.cache) measureTour();
  const { rect, cardH: cachedCardH } = tour.cache;
  const { w: vw, h: vh } = tourViewport();
  const spot = $('tourSpotlight').style;
  const card = $('tourCard');
  const pad = 8; const margin = 12;
  let top = vh * 0.3; let left = vw * 0.1; let width = vw * 0.8; let height = vh * 0.2;
  if (rect) {
    const rTop = rect.top - pageScrollY();
    top = Math.max(rTop - pad, 6);
    const bottom = Math.min(rTop + rect.height + pad, vh - 6);
    left = Math.max(rect.left - pad, 6);
    const right = Math.min(rect.left + rect.width + pad, vw - 6);
    width = Math.max(right - left, 20);
    height = Math.max(bottom - top, 20);
  }
  spot.transform = `translate3d(${Math.round(left)}px, ${Math.round(top)}px, 0)`;
  spot.top = '0px'; spot.left = '0px';
  spot.width = `${Math.round(width)}px`; spot.height = `${Math.round(height)}px`;

  const cardW = Math.min(340, vw - 24);
  const cardH = cachedCardH;
  const below = vh - (top + height) - margin;
  const above = top - margin;
  let cTop;
  if (below >= cardH + margin) cTop = top + height + margin;
  else if (above >= cardH + margin) cTop = top - cardH - margin;
  else cTop = vh - cardH - margin; // target fills the screen: dock the card at the bottom
  const cLeft = clamp(left + width / 2 - cardW / 2, margin, Math.max(margin, vw - cardW - margin));
  const cardY = Math.round(clamp(cTop, margin, Math.max(margin, vh - cardH - margin)));
  card.style.transform = `translate3d(${Math.round(cLeft)}px, ${cardY}px, 0)`;
  card.style.top = '0px'; card.style.left = '0px';
}

let tourRaf = 0;
function schedulePositionTour(remeasure) {
  if (remeasure) tour.cache = null;
  if (tourRaf || !tour.active) return;
  tourRaf = requestAnimationFrame(() => { tourRaf = 0; positionTour(); });
}

function renderTourStep(index) {
  const i = clamp(Math.round(index), 0, TOUR_STEPS.length - 1);
  tour.index = i;
  const step = TOUR_STEPS[i];
  const last = i === TOUR_STEPS.length - 1;
  $('tourStepLabel').textContent = tr(`Step ${i + 1} of ${TOUR_STEPS.length}`);
  $('tourTitle').textContent = step.title;
  $('tourBody').textContent = step.body;
  $('tourWhy').textContent = step.why;
  $('tourDots').innerHTML = TOUR_STEPS.map((_, k) => `<i class="${k === i ? 'on' : ''}"></i>`).join('');
  $('tourNextBtn').textContent = tr(last ? 'Finish' : 'Next');
  $('tourBackBtn').disabled = i === 0;
  const el = step.target();
  tour.cache = null;
  if (el && el.scrollIntoView && el.getBoundingClientRect) {
    const tall = el.getBoundingClientRect().height > tourViewport().h * 0.6;
    el.scrollIntoView({ block: tall ? 'start' : 'center', behavior: 'auto' });
  }
  positionTour(); // one measurement for this step, then cached
}

function startInvestTour() {
  if (tour.autoTimer) { clearTimeout(tour.autoTimer); tour.autoTimer = null; }
  if (ui.tab !== 'invest') setTab('invest');
  closeInfo();
  tour.prevFocus = document.activeElement;
  tour.active = true;
  $('tourOverlay').hidden = false;
  renderTourStep(0);
  if ($('tourCard').focus) $('tourCard').focus();
}

function endInvestTour() {
  if (tour.autoTimer) { clearTimeout(tour.autoTimer); tour.autoTimer = null; }
  const wasActive = tour.active;
  tour.active = false;
  $('tourOverlay').hidden = true;
  if (wasActive && !us().investTourSeen) { us().investTourSeen = true; save(); }
  if (wasActive && tour.prevFocus && typeof tour.prevFocus.focus === 'function') { try { tour.prevFocus.focus(); } catch (err) { /* ignore */ } }
  tour.prevFocus = null;
}

function tourNext() {
  if (tour.index >= TOUR_STEPS.length - 1) endInvestTour();
  else renderTourStep(tour.index + 1);
}
function tourBack() { if (tour.index > 0) renderTourStep(tour.index - 1); }

/** First visit to Invest & Lab: launch after a short render delay. */
function maybeAutoStartTour() {
  if (us().investTourSeen || tour.active || tour.autoTimer) return;
  tour.autoTimer = setTimeout(() => {
    tour.autoTimer = null;
    if (ui.tab === 'invest' && !us().investTourSeen && !tour.active) startInvestTour();
  }, 450);
}

function bindTour() {
  if (tour.bound) return;
  tour.bound = true;
  $('investGuideBtn').addEventListener('click', startInvestTour);
  $('tourNextBtn').addEventListener('click', tourNext);
  $('tourBackBtn').addEventListener('click', tourBack);
  $('tourSkipBtn').addEventListener('click', endInvestTour);
  document.addEventListener('keydown', (e) => {
    if (!tour.active) return;
    if (e.key === 'ArrowRight') { e.preventDefault(); tourNext(); }
    else if (e.key === 'ArrowLeft') { e.preventDefault(); tourBack(); }
    else if (e.key === 'Escape') { e.preventDefault(); endInvestTour(); }
  });
  window.addEventListener('resize', () => schedulePositionTour(true));
  window.addEventListener('scroll', () => schedulePositionTour(false), { passive: true });
}

/* ========================================================================== */
/* Boot                                                                        */
/* ========================================================================== */

function init() {
  state = loadState();
  market = loadMarketCache(fxr());
  refreshMarket();
  recompute();

  bindHeaderAndTabs();
  bindTimeline();
  bindInvest();
  bindAssets();
  bindTour();
  bindPlan();
  bindSettings();
  bindCloud();

  ui.txDateISO = '';
  ui.splitDraft = { ...us().splitBps };
  setTab('timeline');
  renderAll();
  lastDataFp = dataFingerprint();
  // Signed in: hold pushes and load the account copy first, so defaults never overwrite it.
  const signedInAtBoot = !!SupabaseSync.getSession();
  if (signedInAtBoot) SupabaseSync.holdPush(true);
  save(); // stores display prefs only; financial data lives in the account
  if (signedInAtBoot) {
    toast('Loading your portfolio…', null, 2500);
    setTimeout(() => { loadAccountData('boot'); }, 0);
  }

  window.myuang = { addAsset, removeAsset, unitsLabel, get state() { return state; }, get derived() { return derived; }, get market() { return market; },
    tour: { start: startInvestTour, end: endInvestTour, render: renderTourStep, get index() { return tour.index; }, get active() { return tour.active; }, steps: TOUR_STEPS } };

  if ('serviceWorker' in navigator && (location.protocol === 'https:' || location.hostname === 'localhost')) {
    navigator.serviceWorker.register('./sw.js').catch(() => {});
  }
}

if (document.readyState === 'loading') document.addEventListener('DOMContentLoaded', init);
else init();
