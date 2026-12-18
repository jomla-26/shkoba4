'use strict';
// سيرفر الشكبة الليبية أونلاين - بدون أي مكتبات خارجية
const http = require('http');
const fs = require('fs');
const path = require('path');
const crypto = require('crypto');

const PORT = process.env.PORT || 3000;
const rooms = new Map();

// ====================== منطق اللعبة ======================
function buildDeck() {
  const deck = [];
  for (const s of ['d', 'h', 's', 'c']) {
    for (let v = 1; v <= 10; v++) deck.push({ id: s + v, v: v, s: s });
  }
  for (let i = deck.length - 1; i > 0; i--) {
    const j = Math.floor(Math.random() * (i + 1));
    [deck[i], deck[j]] = [deck[j], deck[i]];
  }
  return deck;
}

function getOptions(card, table) {
  const same = table.filter(t => t.v === card.v);
  if (same.length) return same.map(t => [t.id]);
  const res = [];
  const n = table.length;
  for (let m = 1; m < (1 << n); m++) {
    let sum = 0;
    const ids = [];
    for (let i = 0; i < n; i++) {
      if (m & (1 << i)) { sum += table[i].v; ids.push(table[i].id); }
    }
    if (sum === card.v) res.push(ids);
  }
  return res;
}

function newRound(n, dealer) {
  const R = {
    deck: buildDeck(),
    table: [],
    hands: Array.from({ length: n }, () => []),
    captured: [[], []],
    shkoba: [0, 0],
    shkCount: [0, 0],
    lastTeam: null,
    dealer: dealer,
    turn: (dealer + 1) % n,
    playsInDeal: 0,
    over: false
  };
  for (let i = 0; i < 4; i++) R.table.push(R.deck.pop());
  dealHands(R, n);
  return R;
}

function dealHands(R, n) {
  for (let i = 0; i < 3; i++) for (let s = 0; s < n; s++) R.hands[s].push(R.deck.pop());
  R.playsInDeal = 0;
}

// تنفيذ حركة. الشكبة ما تنحسبش على أول ورقة في التوزيع ولا على آخر ورقة في الجولة
function applyMove(R, n, seat, cardId, option) {
  const hand = R.hands[seat];
  const idx = hand.findIndex(c => c.id === cardId);
  const card = hand.splice(idx, 1)[0];
  const team = seat % 2;
  const res = { seat: seat, card: card, captured: [], shkoba: false };
  const wasFirstInDeal = R.playsInDeal === 0;
  R.playsInDeal++;
  if (option && option.length) {
    const taken = R.table.filter(t => option.includes(t.id));
    R.table = R.table.filter(t => !option.includes(t.id));
    R.captured[team].push(card, ...taken);
    res.captured = taken;
    R.lastTeam = team;
    const isLast = R.deck.length === 0 && R.hands.every(h => h.length === 0);
    if (R.table.length === 0 && !wasFirstInDeal && !isLast) { R.shkoba[team] += card.v; R.shkCount[team]++; res.shkoba = true; res.shkPts = card.v; }
  } else {
    R.table.push(card);
  }
  R.turn = (seat + 1) % n;
  if (R.hands.every(h => h.length === 0)) {
    if (R.deck.length > 0) { dealHands(R, n); res.dealt = true; }
    else {
      if (R.table.length && R.lastTeam !== null) { R.captured[R.lastTeam].push(...R.table); R.table = []; }
      R.over = true;
      res.ended = true;
    }
  }
  return res;
}

function cnt(list, f) { return list.filter(f).length; }

function scoreRound(R) {
  const cap = R.captured;
  const out = { rows: [], pts: [0, 0], dia: [cnt(cap[0], c => c.s === 'd'), cnt(cap[1], c => c.s === 'd')] };
  function cmp(key, a, b) {
    let w = -1;
    if (a > b) w = 0; else if (b > a) w = 1;
    if (R.noCarta !== undefined) w = 1 - R.noCarta;
    if (w >= 0) out.pts[w]++;
    out.rows.push({ key: key, a: a, b: b, w: w });
  }
  cmp('cards', cap[0].length, cap[1].length);
  cmp('dinari', out.dia[0], out.dia[1]);
  cmp('haya', cap[0].some(c => c.s === 'd' && c.v === 7) ? 1 : 0, cap[1].some(c => c.s === 'd' && c.v === 7) ? 1 : 0);
  let a = cnt(cap[0], c => c.v === 7), b = cnt(cap[1], c => c.v === 7), k = 'sevens';
  if (a === b) { a = cnt(cap[0], c => c.v === 6); b = cnt(cap[1], c => c.v === 6); k = 'sixes'; }
  cmp(k, a, b);
  // الشكبة تنحسب بقيمة الورقة اللي نظفت الطاولة
  if (R.noCarta !== undefined) out.noCarta = R.noCarta;
  out.rows.push({ key: 'shkoba', a: R.shkoba[0], b: R.shkoba[1], w: -2, n: [R.shkCount[0], R.shkCount[1]] });
  out.pts[0] += R.shkoba[0];
  out.pts[1] += R.shkoba[1];
  return out;
}

function aiChoose(R, seat) {
  const hand = R.hands[seat], table = R.table;
  const isLastPlay = R.deck.length === 0 && R.hands.reduce((s, h) => s + h.length, 0) === 1;
  const canShk = R.playsInDeal >= 1 && !isLastPlay;
  let best = null, bestScore = -1e9;
  for (const card of hand) {
    const opts = getOptions(card, table);
    if (opts.length) {
      for (const opt of opts) {
        const taken = table.filter(t => opt.includes(t.id)).concat([card]);
        let sc = taken.length * 2;
        for (const c of taken) {
          if (c.s === 'd') sc += 2;
          if (c.v === 7) sc += 4;
          if (c.v === 6) sc += 1;
          if (c.v === 7 && c.s === 'd') sc += 14;
        }
        const left = table.length - opt.length;
        if (left === 0 && canShk) sc += 12 + card.v * 2;
        else if (left > 0) {
          const sum = table.filter(t => !opt.includes(t.id)).reduce((s, t) => s + t.v, 0);
          if (sum <= 10) sc -= 4;
        }
        sc += Math.random();
        if (sc > bestScore) { bestScore = sc; best = { cardId: card.id, option: opt }; }
      }
    } else {
      let w = 0;
      if (card.s === 'd') w += 2;
      if (card.v === 7) w += 5;
      if (card.v === 6) w += 1;
      if (card.v === 7 && card.s === 'd') w += 20;
      let sc = -w * 2;
      const sum = table.reduce((s, t) => s + t.v, 0) + card.v;
      if (sum <= 10) sc -= 20;
      sc -= Math.random();
      if (sc > bestScore) { bestScore = sc; best = { cardId: card.id, option: null }; }
    }
  }
  return best;
}

// ====================== الغرف ======================
const CODE_CHARS = 'ABCDEFGHJKMNPQRSTUVWXYZ23456789';
function makeCode() {
  for (;;) {
    let c = '';
    for (let i = 0; i < 4; i++) c += CODE_CHARS[Math.floor(Math.random() * CODE_CHARS.length)];
    if (!rooms.has(c)) return c;
  }
}
function newPid() { return crypto.randomBytes(12).toString('hex'); }
function cleanName(s, fallback) {
  s = String(s || '').replace(/[<>&"'`]/g, '').trim().slice(0, 14);
  return s || fallback;
}

function createRoom(name, n, game, uid) {
  game = game === 'kh' ? 'kh' : 'sh';
  n = game === 'kh' ? (n === 5 ? 5 : 4) : (n === 4 ? 4 : 2);
  const code = makeCode();
  const pid = newPid();
  const room = {
    code: code, game: game, n: n, players: Array(n).fill(null), hostPid: pid, phase: 'lobby',
    G: null, R: null, clients: new Map(), ready: new Set(), last: null, summary: null,
    winner: null, winReason: null, botTimer: null, touched: Date.now(), evN: 0
  };
  room.players[0] = { pid: pid, name: cleanName(name, 'لاعب 1'), uid: cleanCode(uid), bot: false, connected: false, voice: false };
  rooms.set(code, room);
  return { room: room, pid: pid, seat: 0 };
}

function findSeat(room, pid) { return room.players.findIndex(p => p && p.pid === pid); }

function view(room, pid) {
  if (room.game === 'kh') return khView(room, pid);
  const seat = findSeat(room, pid);
  const R = room.R, G = room.G;
  return {
    code: room.code, n: room.n, phase: room.phase, you: seat, isHost: room.hostPid === pid,
    players: room.players.map((p, i) => p ? {
      seat: i, name: p.name, bot: p.bot, auto: !!p.auto, uid: p.uid || '', connected: p.bot || p.connected, voice: !!p.voice,
      hand: R ? R.hands[i].length : 0
    } : null),
    target: G ? G.target : (room.n === 4 ? 61 : 31),
    total: G ? G.total : [0, 0],
    roundNo: G ? G.roundNo : 0,
    dealer: R ? R.dealer : -1,
    turn: R ? R.turn : -1,
    table: R ? R.table : [],
    myHand: (R && seat >= 0) ? R.hands[seat] : [],
    deck: R ? R.deck.length : 0,
    cap: R ? [R.captured[0].length, R.captured[1].length] : [0, 0],
    shk: R ? R.shkoba : [0, 0],
    shkN: R ? R.shkCount : [0, 0],
    dia: R ? [R.captured[0].filter(c => c.s === 'd').length, R.captured[1].filter(c => c.s === 'd').length] : [0, 0],
    nines: G ? G.nines : [0, 0],
    playsInDeal: R ? R.playsInDeal : 0,
    last: room.last,
    summary: room.summary,
    ready: Array.from(room.ready),
    winner: room.winner,
    winReason: room.winReason
  };
}

function send(res, event, data) {
  try { res.write('event: ' + event + '\ndata: ' + JSON.stringify(data) + '\n\n'); } catch (e) { /* تجاهل */ }
}
function broadcast(room) {
  room.touched = Date.now();
  for (const [pid, res] of room.clients) send(res, 'state', view(room, pid));
}

function pickDealer(G, n) {
  if (G.roundNo === 1) return 0;
  if (G.roundNo === 2) return 1 % n;
  const a = G.total[0], b = G.total[1];
  if (a === b) return (G.lastDealer + 1) % n;
  const team = a < b ? 0 : 1;
  if (n === 2) return team;
  if (G.lastDealer % 2 === team) return G.lastDealer; // فريق الموزع لسه خاسر: يعاود يوزع
  return (G.lastDealer + 1) % n; // وإلا الكارطة تروح لللي على يمينه
}

function startGame(room) {
  if (room.game === 'kh') return khStartGame(room);
  const n = room.n;
  room.G = { total: [0, 0], target: n === 4 ? 61 : 31, roundNo: 0, lastDealer: 0, dealtAt: Array(n).fill(0), nines: [0, 0] };
  room.winner = null;
  room.winReason = null;
  startRound(room);
}

function startRound(room) {
  if (room.game === 'kh') return khStartRound(room);
  const G = room.G;
  G.roundNo++;
  const dealer = pickDealer(G, room.n);
  G.lastDealer = dealer;
  G.dealtAt[dealer] = G.roundNo;
  room.R = newRound(room.n, dealer);
  room.phase = 'playing';
  room.summary = null;
  room.ready = new Set();
  room.last = { type: 'newround', seat: dealer, n: ++room.evN };
  broadcast(room);
  scheduleBot(room);
}

const TURN_MS = +process.env.TURN_MS || 40000;
function scheduleBot(room) {
  if (room.botTimer) { clearTimeout(room.botTimer); room.botTimer = null; }
  if (room.turnTimer) { clearTimeout(room.turnTimer); room.turnTimer = null; }
  room.deadline = 0;
  if (room.phase !== 'playing') return;
  const turnSeat = room.R.turn;
  const p = room.players[turnSeat];
  if (!p) return;
  if (!p.bot && !p.auto) {
    room.deadline = Date.now() + TURN_MS;
    room.turnTimer = setTimeout(() => {
      room.turnTimer = null;
      const q = room.players[turnSeat];
      if (room.phase !== 'playing' || room.R.turn !== turnSeat || !q || q.bot || q.auto) return;
      q.auto = true;
      broadcast(room);
      scheduleBot(room);
    }, TURN_MS);
    return;
  }
  room.botTimer = setTimeout(() => {
    room.botTimer = null;
    if (room.phase !== 'playing') return;
    const seat = room.R.turn;
    const q = room.players[seat];
    if (!q || !(q.bot || q.auto)) return;
    if (room.game === 'kh') { if (room.R.plays === 0 && khAces(room.R, seat) >= 3) { khRedeal(room, seat); return; } const c = khAi(room.R, seat); khDoMove(room, seat, c ? c.id : null, true, !c); return; }
    const m = aiChoose(room.R, seat);
    doMove(room, seat, m.cardId, m.option);
  }, process.env.FAST ? 2 : 1100 + Math.random() * 600);
}

function doMove(room, seat, cardId, option, call) {
  const R = room.R;
  const res = applyMove(R, room.n, seat, cardId, option);
  if (res.dealt && R.deck.length === 0 && !call && !(room.players[seat] && (room.players[seat].bot || room.players[seat].auto))) R.noCarta = seat % 2;
  room.last = { type: 'move', seat: seat, card: res.card, captured: res.captured, shkoba: res.shkoba, pts: res.shkPts || 0, dealt: !!res.dealt, n: ++room.evN };
  if (R.over) endRound(room);
  broadcast(room);
  scheduleBot(room);
}

function endRound(room) {
  const G = room.G;
  const sc = scoreRound(room.R);
  sc.roundNo = G.roundNo;
  let win = null, special = null;
  for (let t = 0; t < 2; t++) {
    const d = sc.dia[t];
    if (d >= 10) { win = t; special = { type: 'ten', team: t }; }
    else if (d === 9) {
      G.nines[t]++;
      if (G.nines[t] >= 2) { win = t; special = { type: 'nine2', team: t }; }
      else { special = { type: 'nine', team: t }; sc.pts = [0, 0]; G.total[1 - t] = 0; }
    } else if (d === 8) { special = { type: 'bonus', team: t }; sc.pts[t] += 10; }
  }
  sc.special = special;
  if (win === null) { G.total[0] += sc.pts[0]; G.total[1] += sc.pts[1]; }
  sc.totalAfter = G.total.slice();
  if (win !== null) {
    room.winner = win;
    room.winReason = special.type;
    room.phase = 'over';
  } else {
    const a = G.total[0] >= G.target, b = G.total[1] >= G.target;
    if (a && b) {
      G.target += 10;
      sc.extended = G.target;
      room.phase = 'roundEnd';
    } else if (a || b) {
      room.winner = a ? 0 : 1;
      room.winReason = 'score';
      room.phase = 'over';
    } else {
      room.phase = 'roundEnd';
    }
  }
  room.summary = sc;
  room.ready = new Set();
}

function validateMove(room, seat, cardId, option) {
  if (room.phase !== 'playing') return 'اللعبة مش شغالة';
  const R = room.R;
  if (R.turn !== seat) return 'مش دورك';
  const card = R.hands[seat].find(c => c.id === cardId);
  if (!card) return 'الورقة هادي مش عندك';
  const opts = getOptions(card, R.table);
  if (opts.length === 0) {
    if (option && option.length) return 'ما تقدرش تاكل بالورقة هادي';
    return null;
  }
  if (!Array.isArray(option)) return 'لازم تاكل';
  const ok = opts.some(o => o.length === option.length && o.every(id => option.includes(id)));
  return ok ? null : 'أكل غلط';
}


// ====================== لعبة خمسات ======================
const KH_SUITS = ['d', 'h', 's', 'c'];
function khPts(c) { return c.v === 1 ? 25 : (c.v >= 8 ? 10 : 5); }
function khNewRound(n) {
  const deck = buildDeck();
  const hands = Array.from({ length: n }, () => []);
  deck.forEach((c, i) => hands[i % n].push(c));
  hands.forEach(h => h.sort((a, b) => KH_SUITS.indexOf(a.s) - KH_SUITS.indexOf(b.s) || a.v - b.v));
  const board = { d: null, h: null, s: null, c: null };
  let start = 0;
  hands.forEach((h, i) => { if (h.some(c => c.id === 'd5')) start = i; });
  return { hands: hands, board: board, turn: start, starter: start, bonus: Array(n).fill(0), pen: Array(n).fill(0), over: false, closer: -1, closeCard: null, plays: 0 };
}
function khCanPlay(board, c, first) {
  if (first) return c.id === 'd5';
  const b = board[c.s];
  if (!b) return c.v === 5;
  return c.v === b[0] - 1 || c.v === b[1] + 1;
}
function khPlayable(R, seat) { return R.hands[seat].filter(c => khCanPlay(R.board, c, R.plays === 0)); }
function khApply(R, n, seat, cardId, call) {
  const hand = R.hands[seat];
  const card = hand.splice(hand.findIndex(c => c.id === cardId), 1)[0];
  const b = R.board[card.s];
  if (!b) R.board[card.s] = [card.v, card.v];
  else if (card.v < b[0]) b[0] = card.v; else b[1] = card.v;
  R.plays++;
  const res = { seat: seat, card: card, suit: false, penalty: false, call: !!call };
  const bb = R.board[card.s];
  if (bb[0] === 1 && bb[1] === 10) { R.bonus[seat] -= 10; res.suit = true; }
  if (hand.length === 1 && !call) { R.pen[seat] += 10; res.penalty = true; }
  if (hand.length === 0) { R.over = true; R.closer = seat; R.closeCard = card; }
  else R.turn = (seat + 1) % n;
  return res;
}
function khScore(R, n) {
  const rows = [];
  for (let i = 0; i < n; i++) {
    const hp = R.hands[i].reduce((s, c) => s + khPts(c), 0);
    let delta = hp + R.bonus[i] + R.pen[i];
    let closeBonus = 0;
    if (i === R.closer) closeBonus = R.closeCard.v === 5 ? -25 : -10;
    delta += closeBonus;
    rows.push({ seat: i, hand: hp, left: R.hands[i].length, suit: R.bonus[i], pen: R.pen[i], close: closeBonus, delta: delta });
  }
  return { rows: rows, closer: R.closer };
}
function khAi(R, seat) {
  const opts = khPlayable(R, seat);
  if (!opts.length) return null;
  let best = null, bs = -1e9;
  for (const c of opts) {
    const b = R.board[c.s];
    let sc = khPts(c) + Math.random() * 4;
    if (b && ((c.v < b[0] && c.v === 1 && b[1] === 10) || (c.v > b[1] && c.v === 10 && b[0] === 1))) sc += 30;
    if (!b) sc -= 6;
    if (R.hands[seat].length === 2) sc += 0;
    if (sc > bs) { bs = sc; best = c; }
  }
  return best;
}
function khAces(R, seat) { return R.hands[seat].filter(c => c.v === 1).length; }
function khRedeal(room, seat) {
  room.R = khNewRound(room.n);
  room.last = { type: 'redeal', seat: seat, n: ++room.evN };
  broadcast(room);
  scheduleBot(room);
}
function khStartGame(room) {
  room.G = { total: Array(room.n).fill(0), target: 200, roundNo: 0 };
  room.winner = null; room.winReason = null;
  khStartRound(room);
}
function khStartRound(room) {
  room.G.roundNo++;
  room.R = khNewRound(room.n);
  room.phase = 'playing'; room.summary = null; room.ready = new Set();
  room.last = { type: 'newround', seat: room.R.turn, n: ++room.evN };
  broadcast(room);
  scheduleBot(room);
}
function khEnd(room) {
  const G = room.G, sc = khScore(room.R, room.n);
  sc.roundNo = G.roundNo;
  sc.rows.forEach(r => { G.total[r.seat] += r.delta; });
  sc.total = G.total.slice();
  if (G.total.some(t => t >= G.target)) {
    let w = 0;
    G.total.forEach((t, i) => { if (t < G.total[w]) w = i; });
    room.winner = w; room.winReason = 'score'; room.phase = 'over';
  } else room.phase = 'roundEnd';
  room.summary = sc; room.ready = new Set();
}
function khDoMove(room, seat, cardId, call, pass) {
  const R = room.R;
  if (pass) room.last = { type: 'pass', seat: seat, n: ++room.evN, };
  const nxt = () => { R.turn = (seat + 1) % room.n; };
  if (pass) nxt();
  else {
    const res = khApply(R, room.n, seat, cardId, call);
    room.last = { type: 'move', seat: seat, card: res.card, suit: res.suit, penalty: res.penalty, one: R.hands[seat].length === 1, n: ++room.evN };
    if (R.over) khEnd(room);
  }
  broadcast(room);
  scheduleBot(room);
}
function khView(room, pid) {
  const seat = findSeat(room, pid), R = room.R, G = room.G;
  return {
    game: 'kh', code: room.code, n: room.n, phase: room.phase, you: seat, isHost: room.hostPid === pid,
    players: room.players.map((p, i) => p ? { seat: i, name: p.name, bot: p.bot, auto: !!p.auto, uid: p.uid || '', connected: p.bot || p.connected, voice: !!p.voice, hand: R ? R.hands[i].length : 0 } : null),
    target: 200, total: G ? G.total : [], roundNo: G ? G.roundNo : 0,
    turn: R ? R.turn : -1, board: R ? R.board : null,
    myHand: (R && seat >= 0) ? R.hands[seat] : [],
    playable: (R && seat >= 0 && room.phase === 'playing' && R.turn === seat) ? khPlayable(R, seat).map(c => c.id) : [],
    plays: R ? R.plays : 0,
    last: room.last, summary: room.summary, ready: Array.from(room.ready), winner: room.winner, winReason: room.winReason
  };
}

// ====================== HTTP ======================
function readBody(req) {
  return new Promise((resolve, reject) => {
    let data = '';
    req.on('data', ch => { data += ch; if (data.length > 20000) { req.destroy(); reject(new Error('big')); } });
    req.on('end', () => { try { resolve(data ? JSON.parse(data) : {}); } catch (e) { reject(e); } });
    req.on('error', reject);
  });
}
function json(res, code, obj) {
  res.writeHead(code, { 'Content-Type': 'application/json; charset=utf-8', 'Cache-Control': 'no-store' });
  res.end(JSON.stringify(obj));
}

function getRoomPlayer(b) {
  const room = rooms.get(String(b.room || '').toUpperCase());
  if (!room) return { err: 'الغرفة مش موجودة' };
  const seat = findSeat(room, b.pid);
  if (seat < 0) return { err: 'مش عضو في الغرفة' };
  return { room: room, seat: seat };
}

// ===== الأصدقاء والدعوات =====
const users = new Map(); // code -> { name, clients:Set, seen }
function cleanCode(c) { return String(c || '').toUpperCase().replace(/[^A-Z0-9]/g, '').slice(0, 6); }
function userOnline(u) { return !!(u && u.clients.size); }
function sendUser(u, event, data) { for (const r of u.clients) send(r, event, data); }

async function handleApi(req, res, pathname) {
  let b = {};
  if (req.method === 'POST') {
    try { b = await readBody(req); } catch (e) { return json(res, 400, { error: 'طلب غلط' }); }
  }
  if (pathname === '/api/config') {
    const ice = [{ urls: 'stun:stun.l.google.com:19302' }, { urls: 'stun:stun1.l.google.com:19302' }];
    if (!process.env.TURN_URL) {
      ice.push({ urls: ['turn:openrelay.metered.ca:80', 'turn:openrelay.metered.ca:443', 'turn:openrelay.metered.ca:443?transport=tcp'], username: 'openrelayproject', credential: 'openrelayproject' });
    } else {
      ice.push({ urls: process.env.TURN_URL.split(','), username: process.env.TURN_USER || '', credential: process.env.TURN_PASS || '' });
    }
    return json(res, 200, { iceServers: ice });
  }
  if (pathname === '/api/create') {
    const r = createRoom(b.name, Number(b.n), b.game, b.uid);
    return json(res, 200, { room: r.room.code, pid: r.pid });
  }
  if (pathname === '/api/join') {
    const room = rooms.get(String(b.room || '').toUpperCase());
    if (!room) return json(res, 404, { error: 'الغرفة مش موجودة' });
    if (room.phase !== 'lobby') return json(res, 400, { error: 'اللعبة بدات' });
    const seat = room.players.findIndex(p => !p);
    if (seat < 0) return json(res, 400, { error: 'الغرفة مليانة' });
    const pid = newPid();
    room.players[seat] = { pid: pid, name: cleanName(b.name, 'لاعب ' + (seat + 1)), uid: cleanCode(b.uid), bot: false, connected: false, voice: false };
    broadcast(room);
    return json(res, 200, { room: room.code, pid: pid });
  }
  if (pathname === '/api/friends/status') {
    const out = {};
    for (const c of (Array.isArray(b.codes) ? b.codes : []).slice(0, 50)) {
      const code = cleanCode(c), u = users.get(code);
      out[code] = u ? { known: true, name: u.name, online: userOnline(u) } : { known: false, online: false };
    }
    return json(res, 200, out);
  }
  if (pathname === '/api/friendreq') {
    const from = users.get(cleanCode(b.from)), to = users.get(cleanCode(b.to));
    if (!from || !to || !userOnline(to)) return json(res, 400, { error: 'صاحبك مش متصل' });
    sendUser(to, 'friendreq', { fromCode: cleanCode(b.from), fromName: from.name });
    return json(res, 200, { ok: true });
  }
  if (pathname === '/api/invite') {
    const from = users.get(cleanCode(b.from)), to = users.get(cleanCode(b.to));
    const room = rooms.get(String(b.room || '').toUpperCase());
    if (!from || !room) return json(res, 400, { error: 'الغرفة مش موجودة' });
    if (!to || !userOnline(to)) return json(res, 400, { error: 'صاحبك مش متصل توا' });
    if (room.phase !== 'lobby' || room.players.every(p => p)) return json(res, 400, { error: 'الغرفة مليانة أو بدات' });
    sendUser(to, 'invite', { fromName: from.name, room: room.code, game: room.game === 'kh' ? 'خمسات' : 'شكبة', n: room.n });
    return json(res, 200, { ok: true });
  }
  const g = getRoomPlayer(b);
  if (g.err) return json(res, 404, { error: g.err });
  const room = g.room, seat = g.seat;

  if (pathname === '/api/addbot') {
    if (room.hostPid !== b.pid || room.phase !== 'lobby') return json(res, 400, { error: 'ما تقدرش' });
    const s = room.players.findIndex(p => !p);
    if (s < 0) return json(res, 400, { error: 'الغرفة مليانة' });
    room.players[s] = { pid: 'bot' + s, name: (k => k ? 'علي ' + (k + 1) : 'علي')(room.players.filter(p => p && p.bot).length), bot: true, connected: true, voice: false };
    broadcast(room);
    return json(res, 200, { ok: true });
  }
  if (pathname === '/api/removebot') {
    if (room.hostPid !== b.pid || room.phase !== 'lobby') return json(res, 400, { error: 'ما تقدرش' });
    for (let i = room.n - 1; i >= 0; i--) {
      if (room.players[i] && room.players[i].bot) { room.players[i] = null; break; }
    }
    broadcast(room);
    return json(res, 200, { ok: true });
  }
  if (pathname === '/api/start') {
    if (room.hostPid !== b.pid) return json(res, 400, { error: 'صاحب الغرفة بس يبدا' });
    if (room.phase !== 'lobby' && room.phase !== 'over') return json(res, 400, { error: 'اللعبة شغالة' });
    if (room.players.some(p => !p)) return json(res, 400, { error: 'لسه ناقص لاعبين' });
    startGame(room);
    return json(res, 200, { ok: true });
  }
  if (pathname === '/api/resume') {
    const me = room.players[seat];
    if (me && me.auto) { me.auto = false; broadcast(room); scheduleBot(room); }
    return json(res, 200, { ok: true });
  }
  if (pathname === '/api/redeal' && room.game === 'kh') {
    if (room.phase !== 'playing' || room.R.plays !== 0) return json(res, 400, { error: 'فات الوقت، 5 ديناري اتلعبت' });
    if (khAces(room.R, seat) < 3) return json(res, 400, { error: 'لازم يكون عندك 3 لاصات' });
    khRedeal(room, seat);
    return json(res, 200, { ok: true });
  }
  if (pathname === '/api/move' && room.game === 'kh') {
    if (room.phase !== 'playing' || room.R.turn !== seat) return json(res, 400, { error: 'مش دورك' });
    if (b.pass) {
      if (khPlayable(room.R, seat).length) return json(res, 400, { error: 'عندك ورقة تتلعب، ما تقدرش تقول ما عنديش' });
      khDoMove(room, seat, null, false, true);
      return json(res, 200, { ok: true });
    }
    const c = room.R.hands[seat].find(x => x.id === b.cardId);
    if (!c || !khCanPlay(room.R.board, c, room.R.plays === 0)) return json(res, 400, { error: 'الورقة هادي ما تتلعبش' });
    khDoMove(room, seat, c.id, !!b.call, false);
    return json(res, 200, { ok: true });
  }
  if (pathname === '/api/move') {
    const err = validateMove(room, seat, b.cardId, b.option);
    if (err) return json(res, 400, { error: err });
    doMove(room, seat, b.cardId, b.option || null, !!b.call);
    return json(res, 200, { ok: true });
  }
  if (pathname === '/api/next') {
    if (room.phase !== 'roundEnd') return json(res, 200, { ok: true });
    room.ready.add(seat);
    const humans = room.players.map((p, i) => ({ p: p, i: i })).filter(x => x.p && !x.p.bot && x.p.connected);
    if (humans.every(x => room.ready.has(x.i))) startRound(room);
    else broadcast(room);
    return json(res, 200, { ok: true });
  }
  if (pathname === '/api/voice') {
    room.players[seat].voice = !!b.on;
    broadcast(room);
    return json(res, 200, { ok: true });
  }
  if (pathname === '/api/emoji') {
    const OK = ['😂', '😭', '😢', '😡', '😎', '😱', '😍', '🤔', '⏰', '👏', '👍', '🔥', '😜', '🥱', '🙏', '💪'];
    if (!OK.includes(b.e)) return json(res, 400, { error: 'x' });
    const me = room.players[seat], now = Date.now();
    if (now - (me.lastEmoji || 0) < 900) return json(res, 200, { ok: true });
    me.lastEmoji = now;
    for (const [, r] of room.clients) send(r, 'emoji', { seat: seat, e: b.e });
    return json(res, 200, { ok: true });
  }
  if (pathname === '/api/signal') {
    const to = room.players[Number(b.to)];
    if (to && room.clients.has(to.pid)) send(room.clients.get(to.pid), 'signal', { from: seat, data: b.data });
    return json(res, 200, { ok: true });
  }
  if (pathname === '/api/leave') {
    if (room.phase === 'lobby') {
      if (room.hostPid === b.pid) {
        for (const [, r] of room.clients) { try { r.end(); } catch (e) { /* x */ } }
        rooms.delete(room.code);
      } else {
        room.players[seat] = null;
        const c = room.clients.get(b.pid);
        if (c) { try { c.end(); } catch (e) { /* x */ } room.clients.delete(b.pid); }
        broadcast(room);
      }
    } else {
      const me = room.players[seat];
      me.bot = true; me.connected = true; me.voice = false; me.pid = 'bot' + seat;
      me.name = me.name + ' 🤖';
      const c = room.clients.get(b.pid);
      if (c) { try { c.end(); } catch (e) { /* x */ } room.clients.delete(b.pid); }
      const humans = room.players.filter(p => p && !p.bot);
      if (!humans.length) {
        if (room.botTimer) clearTimeout(room.botTimer); if (room.turnTimer) clearTimeout(room.turnTimer);
        rooms.delete(room.code);
      } else {
        if (room.hostPid === b.pid) room.hostPid = humans[0].pid;
        if (room.phase === 'roundEnd') {
          const hs = room.players.map((p, i) => ({ p: p, i: i })).filter(x => x.p && !x.p.bot && x.p.connected);
          if (hs.every(x => room.ready.has(x.i))) startRound(room); else broadcast(room);
        } else { broadcast(room); scheduleBot(room); }
      }
    }
    return json(res, 200, { ok: true });
  }
  return json(res, 404, { error: 'مش موجود' });
}

const server = http.createServer((req, res) => {
  const u = new URL(req.url, 'http://x');
  const pathname = u.pathname;
  if (pathname === '/presence') {
    const code = cleanCode(u.searchParams.get('code'));
    if (code.length !== 6) { res.writeHead(400); return res.end('no'); }
    const name = cleanName(u.searchParams.get('name'), 'لاعب');
    let usr = users.get(code);
    if (!usr) { if (users.size > 5000) users.clear(); usr = { name: name, clients: new Set() }; users.set(code, usr); }
    usr.name = name; usr.clients.add(res);
    res.writeHead(200, { 'Content-Type': 'text/event-stream', 'Cache-Control': 'no-cache, no-transform', 'Connection': 'keep-alive', 'X-Accel-Buffering': 'no' });
    res.write('retry: 3000\n\n');
    const hb = setInterval(() => { try { res.write(': hb\n\n'); } catch (e) { /* x */ } }, 25000);
    req.on('close', () => { clearInterval(hb); usr.clients.delete(res); });
    return;
  }
  if (pathname === '/events') {
    const room = rooms.get(String(u.searchParams.get('room') || '').toUpperCase());
    const pid = u.searchParams.get('pid');
    const seat = room ? findSeat(room, pid) : -1;
    if (!room || seat < 0) { res.writeHead(404); return res.end('no'); }
    res.writeHead(200, {
      'Content-Type': 'text/event-stream', 'Cache-Control': 'no-cache, no-transform',
      'Connection': 'keep-alive', 'X-Accel-Buffering': 'no'
    });
    res.write('retry: 2000\n\n');
    const old = room.clients.get(pid);
    if (old) { try { old.end(); } catch (e) { /* x */ } }
    room.clients.set(pid, res);
    room.players[seat].connected = true;
    broadcast(room);
    req.on('close', () => {
      if (room.clients.get(pid) === res) {
        room.clients.delete(pid);
        if (room.players[seat]) { room.players[seat].connected = false; room.players[seat].voice = false; }
        broadcast(room);
      }
    });
    return;
  }
  if (pathname.startsWith('/api/')) {
    return handleApi(req, res, pathname).catch(() => json(res, 500, { error: 'خطأ في السيرفر' }));
  }
  const STATIC = {
    '/': ['index.html', 'text/html; charset=utf-8'],
    '/index.html': ['index.html', 'text/html; charset=utf-8'],
    '/manifest.webmanifest': ['manifest.webmanifest', 'application/manifest+json; charset=utf-8'],
    '/sw.js': ['sw.js', 'application/javascript; charset=utf-8'],
    '/icon-192.png': ['icon-192.png', 'image/png'],
    '/icon-512.png': ['icon-512.png', 'image/png'],
    '/apple-touch-icon.png': ['apple-touch-icon.png', 'image/png']
  };
  if (STATIC[pathname]) {
    const f = STATIC[pathname];
    fs.readFile(path.join(__dirname, f[0]), (err, data) => {
      if (err) { res.writeHead(404); return res.end('مش موجود: ' + f[0]); }
      const cache = f[1].startsWith('image/') ? 'public, max-age=86400' : 'no-cache';
      res.writeHead(200, { 'Content-Type': f[1], 'Cache-Control': cache });
      res.end(data);
    });
    return;
  }
  if (/^\/audio\/[a-z]+\.m4a$/.test(pathname)) {
    fs.readFile(path.join(__dirname, pathname), (err, data) => {
      if (err) { res.writeHead(404); return res.end('not found'); }
      res.writeHead(200, { 'Content-Type': 'audio/mp4', 'Cache-Control': 'public, max-age=86400' });
      res.end(data);
    });
    return;
  }
  if (pathname === '/health') { res.writeHead(200); return res.end('ok'); }
  res.writeHead(404); res.end('not found');
});

// نبض عشان الاتصال ما يتقطعش
setInterval(() => {
  for (const room of rooms.values()) for (const res of room.clients.values()) { try { res.write(': ping\n\n'); } catch (e) { /* x */ } }
}, 20000);
// تنظيف الغرف القديمة
setInterval(() => {
  const now = Date.now();
  for (const [code, room] of rooms) {
    if (room.clients.size === 0 && now - room.touched > 2 * 3600 * 1000) rooms.delete(code);
  }
}, 600000);

if (require.main === module) {
  server.listen(PORT, () => console.log('الشكبة شغالة على البورت ' + PORT));
}
module.exports = { server, getOptions, applyMove, newRound, scoreRound, aiChoose };
