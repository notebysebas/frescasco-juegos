/* Chess rules and a small computer player.
   Board is 0x88: square = rank * 16 + file, rank 0 is orange's back rank.
   Orange (moves first) is positive, teal is negative.
   1 pawn, 2 knight, 3 bishop, 4 rook, 5 queen, 6 king. */
(function (root) {
  'use strict';
  const STEP = { 2: [31, 33, 14, 18, -31, -33, -14, -18], 3: [15, 17, -15, -17], 4: [1, -1, 16, -16] };
  STEP[5] = STEP[6] = STEP[3].concat(STEP[4]);
  const BACK = [4, 2, 3, 5, 6, 3, 2, 4];
  const LET = ' PNBRQK';
  const name = s => 'abcdefgh'[s & 7] + ((s >> 4) + 1);

  class Game {
    constructor() {
      this.b = new Int8Array(128);
      for (let f = 0; f < 8; f++) {
        this.b[f] = BACK[f]; this.b[16 + f] = 1;
        this.b[96 + f] = -1; this.b[112 + f] = -BACK[f];
      }
      this.turn = 1; this.castle = 15; this.ep = -1; this.half = 0;
      this.king = { 1: 4, '-1': 116 };
      this.hist = []; this.keys = [this.key()];
    }
    /* The en passant square counts only when a pawn could really take there. */
    key() {
      let ep = -1;
      if (this.ep >= 0) for (const d of [-1, 1]) {
        const s = this.ep - 16 * this.turn + d;
        if (!(s & 0x88) && this.b[s] === this.turn) ep = this.ep;
      }
      return this.b.join('') + this.turn + ',' + this.castle + ',' + ep;
    }
    attacked(s, by) {
      const b = this.b;
      for (const d of [15, 17]) { const f = s - d * by; if (!(f & 0x88) && b[f] === by) return true; }
      for (const d of STEP[2]) { const f = s + d; if (!(f & 0x88) && b[f] === 2 * by) return true; }
      for (let i = 0; i < 8; i++) {
        const d = STEP[5][i], line = i < 4 ? 3 : 4;
        let f = s + d, n = 1;
        while (!(f & 0x88)) {
          const p = b[f] * by;
          if (b[f]) { if (p === line || p === 5 || (p === 6 && n === 1)) return true; break; }
          f += d; n++;
        }
      }
      return false;
    }
    inCheck(side = this.turn) { return this.attacked(this.king[side], -side); }
    pseudo(capsOnly) {
      const b = this.b, t = this.turn, out = [];
      const add = (f, to, c, x) => out.push(Object.assign({ f, t: to, c, p: 0 }, x));
      for (let s = 0; s < 120; s++) {
        if (s & 0x88) { s += 7; continue; }
        const p = b[s] * t;
        if (p <= 0) continue;
        if (p === 1) {
          const last = t > 0 ? 7 : 0, start = t > 0 ? 1 : 6, up = s + 16 * t;
          const push = (to, c, x) => {
            if (to >> 4 === last) for (const q of [5, 4, 3, 2]) add(s, to, c, { p: q });
            else add(s, to, c, x);
          };
          if (!(up & 0x88) && !b[up]) {
            if (!capsOnly || up >> 4 === last) push(up, 0);
            if (!capsOnly && s >> 4 === start && !b[up + 16 * t]) add(s, up + 16 * t, 0, { d: 1 });
          }
          for (const d of [-1, 1]) {
            const to = up + d;
            if (to & 0x88) continue;
            if (b[to] * t < 0) push(to, b[to]);
            else if (to === this.ep) add(s, to, -t, { e: 1 });
          }
        } else {
          for (const d of STEP[p]) {
            let to = s + d;
            while (!(to & 0x88)) {
              if (b[to]) { if (b[to] * t < 0) add(s, to, b[to]); break; }
              if (!capsOnly) add(s, to, 0);
              if (p === 2 || p === 6) break;
              to += d;
            }
          }
          if (p === 6 && !capsOnly) {
            const k = t > 0 ? 1 : 4, h = t > 0 ? 0 : 112;
            if (s === h + 4 && !this.attacked(s, -t)) {
              if (this.castle & k && !b[h + 5] && !b[h + 6] && !this.attacked(h + 5, -t)) add(s, h + 6, 0, { k: 1 });
              if (this.castle & (k * 2) && !b[h + 3] && !b[h + 2] && !b[h + 1] && !this.attacked(h + 3, -t)) add(s, h + 2, 0, { k: 2 });
            }
          }
        }
      }
      return out;
    }
    make(m) {
      const b = this.b, t = this.turn, p = b[m.f];
      this.hist.push([m, p, this.castle, this.ep, this.half]);
      b[m.f] = 0; b[m.t] = m.p ? m.p * t : p;
      if (m.e) b[m.t - 16 * t] = 0;
      if (m.k) { const h = m.t & 112, r = m.k === 1 ? [7, 5] : [0, 3]; b[h + r[1]] = b[h + r[0]]; b[h + r[0]] = 0; }
      if (p === 6 * t) { this.king[t] = m.t; this.castle &= t > 0 ? 12 : 3; }
      for (const s of [m.f, m.t]) {
        if (s === 7) this.castle &= 14; else if (s === 0) this.castle &= 13;
        else if (s === 119) this.castle &= 11; else if (s === 112) this.castle &= 7;
      }
      this.ep = m.d ? m.f + 16 * t : -1;
      this.half = p === t || m.c ? 0 : this.half + 1;
      this.turn = -t;
    }
    unmake() {
      const [m, p, castle, ep, half] = this.hist.pop(), b = this.b, t = -this.turn;
      this.turn = t; this.castle = castle; this.ep = ep; this.half = half;
      b[m.f] = p; b[m.t] = m.e ? 0 : m.c;
      if (m.e) b[m.t - 16 * t] = m.c;
      if (m.k) { const h = m.t & 112, r = m.k === 1 ? [7, 5] : [0, 3]; b[h + r[0]] = b[h + r[1]]; b[h + r[1]] = 0; }
      if (p === 6 * t) this.king[t] = m.f;
    }
    moves() {
      return this.pseudo().filter(m => {
        this.make(m); const ok = !this.inCheck(-this.turn); this.unmake(); return ok;
      });
    }
    /* Playing and taking back real moves also keeps the repetition list. */
    play(m) { this.make(m); this.keys.push(this.key()); }
    back() { this.unmake(); this.keys.pop(); }
    status() {
      const any = this.moves().length, check = this.inCheck();
      if (!any) return check ? 'mate' : 'stalemate';
      if (this.half >= 100) return 'fifty';
      const now = this.keys[this.keys.length - 1];
      if (this.keys.filter(k => k === now).length >= 3) return 'repetition';
      const left = []; for (let s = 0; s < 120; s++) if (!(s & 0x88) && this.b[s] && Math.abs(this.b[s]) !== 6) left.push([Math.abs(this.b[s]), ((s >> 4) + s) & 1]);
      if (!left.length || (left.length === 1 && left[0][0] < 4 && left[0][0] > 1) ||
        (left.every(x => x[0] === 3) && left.every(x => x[1] === left[0][1]))) return 'material';
      return check ? 'check' : '';
    }
    /* Standard notation. Call it before the move is played. */
    san(m) {
      let s;
      const p = Math.abs(this.b[m.f]);
      if (m.k) s = m.k === 1 ? 'O-O' : 'O-O-O';
      else if (p === 1) s = (m.c ? name(m.f)[0] + 'x' : '') + name(m.t) + (m.p ? '=' + LET[m.p] : '');
      else {
        const same = this.moves().filter(x => x.t === m.t && x.f !== m.f && this.b[x.f] === this.b[m.f]);
        let from = '';
        if (same.length) {
          if (!same.some(x => (x.f & 7) === (m.f & 7))) from = name(m.f)[0];
          else if (!same.some(x => x.f >> 4 === m.f >> 4)) from = name(m.f)[1];
          else from = name(m.f);
        }
        s = LET[p] + from + (m.c ? 'x' : '') + name(m.t);
      }
      this.make(m);
      if (this.inCheck()) s += this.moves().length ? '+' : '#';
      this.unmake();
      return s;
    }
    code(m) { return name(m.f) + name(m.t) + (m.p ? LET[m.p].toLowerCase() : ''); }
    find(code) { return this.moves().find(m => this.code(m) === code); }
  }

  /* ---------- computer player ---------- */
  const VAL = [0, 100, 320, 330, 500, 900, 0];
  const PAWN = [0, 0, 0, 0, 0, 0, 0, 0, 5, 10, 10, -20, -20, 10, 10, 5, 5, -5, -10, 0, 0, -10, -5, 5, 0, 0, 0, 22, 22, 0, 0, 0, 5, 5, 10, 25, 25, 10, 5, 5, 10, 10, 20, 30, 30, 20, 10, 10, 50, 50, 50, 50, 50, 50, 50, 50, 0, 0, 0, 0, 0, 0, 0, 0];
  function place(p, r, f, end) {
    const mid = 3.5 - Math.max(Math.abs(f - 3.5), Math.abs(r - 3.5));
    if (p === 1) return PAWN[r * 8 + f] + (end ? r * 8 : 0);
    if (p === 2) return mid * 14 - 25;
    if (p === 3) return mid * 7 - 8 + (r === 0 ? -8 : 0);
    if (p === 4) return r === 6 ? 15 : (r === 0 && (f === 3 || f === 4) ? 6 : 0);
    if (p === 5) return mid * 3 - 4;
    if (end) return mid * 12 - 15;
    return (r === 0 ? (f > 5 || f < 3 ? 28 : -4) : -22 * r);
  }
  function score(g) {
    let v = 0, big = 0; const b = g.b;
    for (let s = 0; s < 120; s++) if (!(s & 0x88)) { const p = Math.abs(b[s]); if (p > 1 && p < 6) big += VAL[p]; }
    const end = big < 2600;
    for (let s = 0; s < 120; s++) {
      if (s & 0x88) { s += 7; continue; }
      const p = b[s];
      if (p > 0) v += VAL[p] + place(p, s >> 4, s & 7, end);
      else if (p < 0) v -= VAL[-p] + place(-p, 7 - (s >> 4), s & 7, end);
    }
    return v * g.turn;
  }
  const order = (g, ms) => { for (const m of ms) m.o = (m.c ? 10 * VAL[Math.abs(m.c)] - Math.abs(g.b[m.f]) : 0) + (m.p ? VAL[m.p] : 0); return ms.sort((a, b) => b.o - a.o); };

  function best(g, level) {
    const depth = [2, 3, 7][level], stop = Date.now() + [400, 900, 1800][level];
    const OUT = {}; let nodes = 0;
    const tick = () => { if ((++nodes & 511) === 0 && Date.now() > stop) throw OUT; };
    function quiet(a, b) {
      tick();
      const v = score(g);
      if (v >= b) return b; if (v > a) a = v;
      for (const m of order(g, g.pseudo(true))) {
        g.make(m);
        if (g.inCheck(-g.turn)) { g.unmake(); continue; }
        let r; try { r = -quiet(-b, -a); } finally { g.unmake(); }
        if (r >= b) return b; if (r > a) a = r;
      }
      return a;
    }
    function search(d, a, b, ply) {
      tick();
      const check = g.inCheck();
      if (check && ply < 12) d++;
      if (g.half >= 100) return 0;
      if (d <= 0) return quiet(a, b);
      let any = false;
      for (const m of order(g, g.pseudo())) {
        g.make(m);
        if (g.inCheck(-g.turn)) { g.unmake(); continue; }
        any = true;
        let r; try { r = -search(d - 1, -b, -a, ply + 1); } finally { g.unmake(); }
        if (r >= b) return b; if (r > a) a = r;
      }
      return any ? a : check ? ply - 100000 : 0;
    }
    let list = order(g, g.moves()).map(m => ({ m, v: 0, n: Math.random() * [90, 14, 4][level] }));
    if (!list.length) return null;
    try {
      for (let d = 1; d <= depth; d++) {
        let a = -Infinity; const next = [];
        for (const x of list) {
          g.make(x.m);
          let v;
          try {
            const k = g.key();
            v = g.keys.filter(y => y === k).length >= 2 ? 0 : -search(d - 1, -Infinity, a === -Infinity ? Infinity : -(a - 100), 1);
          } finally { g.unmake(); }
          next.push({ m: x.m, v: v + x.n, n: x.n });
          if (v > a) a = v;
        }
        list = next.sort((p, q) => q.v - p.v);
        if (list[0].v > 90000) break;
      }
    } catch (e) { if (e !== OUT) throw e; }
    return g.code(list[0].m);
  }

  /* ---------- checkers ----------
     English rules: men step and capture forward, kings both ways, one square at a time.
     Captures are compulsory and carry on while the same piece can take again.
     Each jump is a move of its own; `chain` is the piece that must keep jumping.
     Same board numbering as chess. 1 is a man, 6 a king, so the king wears the king's helmet. */
  class Checkers {
    constructor() {
      this.b = new Int8Array(128);
      for (let s = 0; s < 120; s++) if (!(s & 0x88) && !(((s >> 4) + s) & 1)) this.b[s] = s >> 4 < 3 ? 1 : s >> 4 > 4 ? -1 : 0;
      this.turn = 1; this.chain = -1; this.half = 0; this.hist = []; this.keys = [this.key()];
    }
    key() { return this.b.join('') + this.turn + ',' + this.chain; }
    from(s, jump, out) {
      const b = this.b, p = b[s], t = this.turn;
      for (const d of p === t ? [15 * t, 17 * t] : [15, 17, -15, -17]) {
        const a = s + d, z = a + d, to = jump ? z : a;
        if (to & 0x88 || to < 0 || b[to] || (jump && b[a] * t >= 0)) continue;
        out.push({ f: s, t: to, c: jump ? b[a] : 0, x: a, p: p === t && to >> 4 === (t > 0 ? 7 : 0) ? 6 : 0, n: this.chain >= 0 });
      }
      return out;
    }
    moves() {
      if (this.chain >= 0) return this.from(this.chain, true, []);
      const own = []; for (let s = 0; s < 120; s++) if (!(s & 0x88) && this.b[s] * this.turn > 0) own.push(s);
      const jumps = []; for (const s of own) this.from(s, true, jumps);
      if (jumps.length) return jumps;
      const steps = []; for (const s of own) this.from(s, false, steps);
      return steps;
    }
    make(m) {
      const b = this.b, p = b[m.f];
      this.hist.push([m, p, this.chain, this.half]);
      b[m.f] = 0; b[m.t] = m.p ? m.p * this.turn : p; if (m.c) b[m.x] = 0;
      this.half = m.c || Math.abs(p) === 1 ? 0 : this.half + 1;
      if (m.c && !m.p && this.from(m.t, true, []).length) this.chain = m.t;   // a new king stops there
      else { this.chain = -1; this.turn = -this.turn; }
    }
    unmake() {
      const [m, p, chain, half] = this.hist.pop();
      this.b[m.t] = 0; this.b[m.f] = p; if (m.c) this.b[m.x] = m.c;
      this.turn = Math.sign(p); this.chain = chain; this.half = half;
    }
    play(m) { this.make(m); this.keys.push(this.key()); }
    back() { this.unmake(); this.keys.pop(); }
    inCheck() { return false; }
    status() {
      if (!this.moves().length) return 'win';
      if (this.half >= 80) return 'fifty';
      const now = this.keys[this.keys.length - 1];
      return this.keys.filter(k => k === now).length >= 3 ? 'repetition' : '';
    }
    san(m) { return name(m.f) + (m.c ? 'x' : '-') + name(m.t); }
    code(m) { return name(m.f) + name(m.t); }
    find(code) { return this.moves().find(m => this.code(m) === code); }
  }
  function weigh(g) {
    let v = 0, mine = 0, all = 0;
    for (let s = 0; s < 120; s++) {
      if (s & 0x88) { s += 7; continue; }
      const p = g.b[s]; if (!p) continue;
      const t = Math.sign(p), r = t > 0 ? s >> 4 : 7 - (s >> 4), f = s & 7;
      const w = Math.abs(p) === 1 ? 100 + r * 4 + (r === 0 ? 9 : 0) + (f > 1 && f < 6 ? 3 : 0) : 160 + (f > 1 && f < 6 && r > 1 && r < 6 ? 10 : 0);
      v += t * w; mine += t * w; all += w;
    }
    return (v + 120 * mine / all) * g.turn;   // when ahead, trades are good
  }
  function bestCheckers(g, level) {
    const depth = [2, 5, 14][level], stop = Date.now() + [300, 700, 1500][level], OUT = {}; let nodes = 0;
    function search(d, a, b, ply) {
      if ((++nodes & 255) === 0 && Date.now() > stop) throw OUT;
      const ms = g.moves(); if (!ms.length) return ply - 100000;
      if (g.half >= 80) return 0;
      if (d <= 0 && !ms[0].c) return weigh(g);
      for (const m of ms) { a = Math.max(a, step(m, d - 1, a, b, ply + 1)); if (a >= b) return b; }
      return a;
    }
    function step(m, d, a, b, ply) {
      const t = g.turn; g.make(m);
      try { return g.turn === t ? search(d + 1, a, b, ply) : -search(d, -b, -a, ply); } finally { g.unmake(); }
    }
    let list = g.moves().map(m => ({ m, v: 0, n: Math.random() * [55, 10, 2][level] }));
    if (list.length < 2) return list.length ? g.code(list[0].m) : null;
    try {
      for (let d = 1; d <= depth; d++) {
        let a = -Infinity; const next = [];
        for (const x of list) {
          g.make(x.m); const k = g.key(); g.unmake();
          const v = g.keys.filter(y => y === k).length >= 2 ? 0 : step(x.m, d - 1, a - 60, Infinity, 1);
          next.push({ m: x.m, v: v + x.n, n: x.n }); if (v > a) a = v;
        }
        list = next.sort((p, q) => q.v - p.v);
        if (list[0].v > 90000) break;
      }
    } catch (e) { if (e !== OUT) throw e; }
    return g.code(list[0].m);
  }

  root.Chess = { Game, best, name };
  root.Checkers = { Game: Checkers, best: bestCheckers, name };
  /* As a worker: gets the game and the moves so far, answers with the next one. */
  if (typeof document === 'undefined' && typeof root.postMessage === 'function') {
    root.onmessage = e => {
      const kit = e.data.kind === 'checkers' ? root.Checkers : root.Chess, g = new kit.Game();
      for (const c of e.data.moves) g.play(g.find(c));
      root.postMessage({ id: e.data.id, move: kit.best(g, e.data.level) });
    };
  }
})(typeof self !== 'undefined' ? self : globalThis);
