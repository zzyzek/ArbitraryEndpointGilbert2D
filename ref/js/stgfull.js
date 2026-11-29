// SPDX-License-Identifier: CC0-1.0
// Dedicated to the public domain under CC0 1.0 Universal.
//
// stgfull.js: reference implementation of the st-Gilbert path stgFull of
// the Lean development (lean/StGilbert/FullMain.lean), for any box and any
// two distinct cells.
//
// Each function below is a transcription of the Lean definition of the same
// name; the Lean file is named above each part. Natural-number arithmetic
// is reproduced exactly: subtraction is truncated at 0 (`sub`), division
// rounds down. A cell is [x, y], a box {x0, y0, w, h}, `null` is `none`, a
// two-path result is [P1, P2, flag].
//
// Stored tables: ../data/tables.json (written by ../tools/export_tables.py
// from the Lean data files); move words are base-4 digit strings, least
// significant digit first.
//
// usage: node stgfull.js w h sx sy tx ty     prints the path, one "x y" per line

(function (root, factory) {
  if (typeof module === 'object' && module.exports) {
    const path = require('path');
    const fs   = require('fs');
    const raw  = JSON.parse(fs.readFileSync(path.join(__dirname, '..', 'data', 'tables.json'), 'utf8'));
    const api  = factory(raw);
    module.exports = api;
    if (require.main === module) {
      const a = process.argv.slice(2).map(Number);
      if (a.length !== 6) {
        console.error('usage: node stgfull.js w h sx sy tx ty');
        process.exit(1);
      }
      const P = api.stgilbert(a[0], a[1], [a[2], a[3]], [a[4], a[5]]);
      for (const p of P) { console.log(p[0] + ' ' + p[1]); }
    }
  }
  else {
    root.StGilbert = factory(root.STG_TABLES || null);
  }
}(typeof globalThis !== 'undefined' ? globalThis : this, function (initialRawTables) {
'use strict';

// ---------------------------------------------------------------------------
// Natural numbers, cells, boxes (Basic.lean, Inv.lean)

const sub = (a, b) => (a > b ? a - b : 0);
const half = (a) => Math.floor(a / 2);
const eq = (p, q) => p[0] === q[0] && p[1] === q[1];
const col = (p) => (p[0] + p[1]) % 2;
const swap = (p) => [p[1], p[0]];
const rev = (L) => L.slice().reverse();
const omap = (v, f) => (v === null ? null : f(v));
const orElse = (v, f) => (v !== null ? v : f());

function findSome(L, f) {
  for (const x of L) {
    const r = f(x);
    if (r !== null) { return r; }
  }
  return null;
}

function adj(p, q) {
  return (p[1] === q[1] && (q[0] === p[0] + 1 || p[0] === q[0] + 1)) ||
         (p[0] === q[0] && (q[1] === p[1] + 1 || p[1] === q[1] + 1));
}

const box = (x0, y0, w, h) => ({ x0, y0, w, h });
const boxO = (U, V) => box(0, 0, U, V);
const mem = (B, p) => B.x0 <= p[0] && p[0] < B.x0 + B.w && B.y0 <= p[1] && p[1] < B.y0 + B.h;
const evenB = (B) => (B.w * B.h) % 2 === 0;
const tr = (o) => (p) => [p[0] + o[0], p[1] + o[1]];
const boxT = (B) => box(B.y0, B.x0, B.h, B.w);
const refl = (B) => (p) => [sub(2 * B.x0 + B.w, p[0] + 1), p[1]];
const reflY = (B) => (p) => [p[0], sub(2 * B.y0 + B.h, p[1] + 1)];

function compat(B, a, b) {
  if (B.w % 2 === 1 && B.h % 2 === 1) {
    const c0 = (B.x0 + B.y0) % 2;
    return col(a) === c0 && col(b) === c0;
  }
  return col(a) !== col(b);
}

const shapeOK = (B) => 4 <= B.w && 4 <= B.h && B.w <= 3 * B.h && B.h <= 3 * B.w;

function nearC(B, k, p) {
  if (!mem(B, p)) { return false; }
  const dx = (k[0] ? sub(B.x0 + B.w, p[0] + 1) : sub(p[0], B.x0));
  const dy = (k[1] ? sub(B.y0 + B.h, p[1] + 1) : sub(p[1], B.y0));
  return dx + dy <= 1;
}

const CORNERS = [[false, false], [true, false], [false, true], [true, true]];

function inv1(B, a, b) {
  if (!(shapeOK(B) && compat(B, a, b))) { return false; }
  for (const ka of CORNERS) {
    for (const kb of CORNERS) {
      if ( (ka[0] !== kb[0] || ka[1] !== kb[1]) && nearC(B, ka, a) && nearC(B, kb, b) ) { return true; }
    }
  }
  return false;
}

// ---------------------------------------------------------------------------
// Move words and checks (Check.lean, CheckB.lean)

function mv(p, d) {
  if      (d === 0) { return [p[0] + 1, p[1]]; }
  else if (d === 1) { return [sub(p[0], 1), p[1]]; }
  else if (d === 2) { return [p[0], p[1] + 1]; }
  return [p[0], sub(p[1], 1)];
}

// `decode n p m`: the n + 1 cells from p along the word m.
//
function decode(n, p, m) {
  const out = [p];
  let q = p;
  for (let i = 0; i < n; i++) {
    q = mv(q, (i < m.length ? m.charCodeAt(i) - 48 : 0));
    out.push(q);
  }
  return out;
}

function chainB(P) {
  for (let i = 0; i + 1 < P.length; i++) {
    if (!adj(P[i], P[i + 1])) { return false; }
  }
  return true;
}

function pathB(P, a, b) {
  return P.length > 0 && eq(P[0], a) && eq(P[P.length - 1], b) && chainB(P);
}

function coverB(B, J, S) {
  if (J.length !== S.length) { return false; }
  for (let i = 0; i < J.length; i++) {
    if (!pathB(S[i], J[i][0], J[i][1])) { return false; }
  }
  let n = 0;
  for (const P of S) { n += P.length; }
  if (n !== B.w * B.h) { return false; }
  const seen = new Uint8Array(B.w * B.h);
  for (const P of S) {
    for (const p of P) {
      if (!mem(B, p)) { return false; }
      const i = (p[1] - B.y0) * B.w + (p[0] - B.x0);
      if (seen[i]) { return false; }
      seen[i] = 1;
    }
  }
  return true;
}

// ---------------------------------------------------------------------------
// Tables

function buildTables(raw) {
  // `List.lookup` takes the first row with the key.
  //
  const rows = (L) => {
    const m = new Map();
    for (const r of L) { if (!m.has(r[0])) { m.set(r[0], r.slice(1)); } }
    return m;
  };
  const outer = (L) => {
    const m = new Map();
    for (const [k, rs] of L) { if (!m.has(k)) { m.set(k, rows(rs)); } }
    return m;
  };
  const prime = new Map();
  for (const [w, h, ps] of raw.prime) {
    const key = w + ',' + h;
    if (prime.has(key)) { continue; }
    const m = new Map();
    for (const [s, t, P] of ps) {
      const k = s[0] + ',' + s[1] + ',' + t[0] + ',' + t[1];
      if (!m.has(k)) { m.set(k, P); }
    }
    prime.set(key, m);
  }
  return {
    tab1: outer(raw.tab1), tab2: outer(raw.tab2), tabG: outer(raw.tabG), tabT: outer(raw.tabT),
    tabZo: outer(raw.tabZo), tabZs: outer(raw.tabZs), tabW: outer(raw.tabW), prime,
  };
}

let TAB = (initialRawTables ? buildTables(initialRawTables) : null);

function initTables(raw) {
  TAB = buildTables(raw);
  return true;
}

function isReady() {
  return TAB !== null;
}

function lookup2(T, k1, k2) {
  const r = T.get(k1);
  if (r === undefined) { return null; }
  const v = r.get(k2);
  return (v === undefined ? null : v);
}

// ---------------------------------------------------------------------------
// Corner leaves (Leaf.lean)

const key4 = (a, b) => ((a[0] * 12 + a[1]) * 12 + b[0]) * 12 + b[1];

function look1(w, h, a, b) {
  const v = lookup2(TAB.tab1, w * 12 + h, key4(a, b));
  return (v === null ? '' : v[0]);
}

const leafPath1 = (w, h, a, b) => decode(sub(w * h, 1), a, look1(w, h, a, b));
const flipK = (q, p) => (col(q) === col(p) ? 1 : 0);
const sj2 = (cs, M, Bc) => [sub(cs, 1), sub(sub(M, 1), flipK([sub(cs, 1), sub(M, 1)], Bc))];

function look2(cs, M, A, Bc) {
  const v = lookup2(TAB.tab2, cs * 12 + M, key4(A, Bc));
  return (v === null ? [0, '', ''] : v);
}

function stripPaths0(cs, M, A, Bc) {
  const e = look2(cs, M, A, Bc);
  return [decode(e[0], A, e[1]), decode(sub(sub(cs * M, e[0]), 2), sj2(cs, M, Bc), e[2])];
}

// ---------------------------------------------------------------------------
// Corner jobs (Corner.lean)

const toO = (B, p) => [sub(p[0], B.x0), sub(p[1], B.y0)];
const leafPath = (B, a, b) => leafPath1(B.w, B.h, toO(B, a), toO(B, b)).map(tr([B.x0, B.y0]));

function cut1(w, h) { return ((h % 2 === 1 && half(w) % 2 === 1) ? sub(half(w), 1) : half(w)); }
function r2a(w, h) { return ((w % 2 === 1 && half(h) % 2 === 1) ? sub(half(h), 1) : half(h)); }

function ok2a(w, h) {
  const r = r2a(w, h);
  return 4 <= r && 4 <= sub(h, r) && w <= 3 * r && w <= 3 * sub(h, r);
}

function cs2b(w, h) {
  const m = Math.min(half(w), 3 * half(h));
  return (m % 2 === 0 ? m : sub(m, 1));
}

function r3h(h) { return (half(h) % 2 === 0 ? half(h) : sub(half(h), 1)); }

const lox = (B, c) => box(B.x0, B.y0, c, B.h);
const hix = (B, c) => box(B.x0 + c, B.y0, sub(B.w, c), B.h);
const loy = (B, c) => box(B.x0, B.y0, B.w, c);
const hiy = (B, c) => box(B.x0, B.y0 + c, B.w, sub(B.h, c));

function h3j1u(B, a) {
  const y = sub(B.y0 + r3h(B.h), 1);
  return [B.x0 + flipK([B.x0, y], a), y];
}
const h3j1v = (B, a) => [h3j1u(B, a)[0], B.y0 + r3h(B.h)];

function h3j2u(B, b) {
  const x = sub(B.x0 + B.w, 1), y = sub(B.y0 + r3h(B.h), 1);
  return [sub(x, flipK([x, y], b)), y];
}
const h3j2v = (B, b) => [h3j2u(B, b)[0], B.y0 + r3h(B.h)];

function j1u(B, a) {
  const x = sub(B.x0 + cut1(B.w, B.h), 1);
  return [x, B.y0 + flipK([x, B.y0], a)];
}
const j1v = (B, a) => [B.x0 + cut1(B.w, B.h), j1u(B, a)[1]];

function j2u(B, a) {
  const y = sub(B.y0 + r2a(B.w, B.h), 1);
  return [sub(sub(B.x0 + B.w, 1), flipK([sub(B.x0 + B.w, 1), y], a)), y];
}
const j2v = (B, a) => [j2u(B, a)[0], B.y0 + r2a(B.w, B.h)];

function ujS1(B, a) {
  const x = sub(B.x0 + cs2b(B.w, B.h), 1);
  return [x, B.y0 + flipK([x, B.y0], a)];
}
const ujR1 = (B, a) => [B.x0 + cs2b(B.w, B.h), ujS1(B, a)[1]];

function ujS2(B, b) {
  const x = sub(B.x0 + cs2b(B.w, B.h), 1);
  return [x, sub(sub(B.y0 + B.h, 1), flipK([x, sub(B.y0 + B.h, 1)], b))];
}
const ujR2 = (B, b) => [B.x0 + cs2b(B.w, B.h), ujS2(B, b)[1]];

function sPath(B, a, b, i) {
  const L = stripPaths0(cs2b(B.w, B.h), B.h, toO(B, a), toO(B, b)).map((P) => P.map(tr([B.x0, B.y0])));
  return (i < L.length ? L[i] : []);
}

function case1(go, B, a, b) {
  const c = cut1(B.w, B.h);
  return go(lox(B, c), a, j1u(B, a)).concat(go(hix(B, c), j1v(B, a), b));
}

function case2a(go, B, a, b) {
  const r = r2a(B.w, B.h);
  return go(loy(B, r), a, j2u(B, a)).concat(go(hiy(B, r), j2v(B, a), b));
}

function case2b(go, B, a, b) {
  const cs = cs2b(B.w, B.h);
  if (cs <= 11 && B.h <= 11) {
    return sPath(B, a, b, 0).concat(go(hix(B, cs), ujR1(B, a), ujR2(B, b)), sPath(B, a, b, 1));
  }
  return go(loy(lox(B, cs), half(B.h)), a, ujS1(B, a)).concat(
    go(hix(B, cs), ujR1(B, a), ujR2(B, b)),
    go(hiy(lox(B, cs), half(B.h)), ujS2(B, b), b));
}

function case3(go, B, a, b) {
  const r = r3h(B.h), m = half(B.w);
  return go(lox(loy(B, r), m), a, h3j1u(B, a)).concat(
    go(hiy(B, r), h3j1v(B, a), h3j2v(B, b)),
    go(hix(loy(B, r), m), h3j2u(B, b), b));
}

function stepB(go, B, a, b) {
  if (a[1] <= B.y0 + 1 && b[1] <= B.y0 + 1 && 2 * B.w <= 3 * B.h) { return case3(go, B, a, b); }
  return case1(go, B, a, b);
}

function stepF(go, B, a, b) {
  if (b[0] <= B.x0 + 1) {
    if (2 * B.w <= 3 * B.h) {
      const goT = (B1, a1, b1) => go(boxT(B1), swap(a1), swap(b1)).map(swap);
      return case3(goT, boxT(B), swap(a), swap(b)).map(swap);
    }
    return (ok2a(B.w, B.h) ? case2a(go, B, a, b) : case2b(go, B, a, b));
  }
  if (B.y0 + B.h <= a[1] + 2 && B.y0 + B.h <= b[1] + 2) {
    const f = reflY(B);
    return stepB(go, B, f(a), f(b)).map(f);
  }
  return stepB(go, B, a, b);
}

const first = (B, a, b) => a[0] <= B.x0 + 1 && (!(b[0] <= B.x0 + 1) || a[1] <= B.y0 + 1);

function stepS(go, B, a, b) {
  return (first(B, a, b) ? stepF(go, B, a, b) : rev(stepF(go, B, b, a)));
}

function core(go, B, a, b) {
  if (B.w <= 11) { return leafPath(B, a, b); }
  if (B.x0 + 1 < a[0] && B.x0 + 1 < b[0]) {
    const f = refl(B);
    return stepS(go, B, f(a), f(b)).map(f);
  }
  return stepS(go, B, a, b);
}

function solve(n, B, a, b) {
  if (n === 0) { return [a]; }
  const go = (B1, a1, b1) => solve(n - 1, B1, a1, b1);
  if (B.h <= B.w) { return core(go, B, a, b); }
  return core(go, boxT(B), swap(a), swap(b)).map(swap);
}

const stPath = (B, a, b) => solve(B.w + B.h, B, a, b);

// ---------------------------------------------------------------------------
// Frames and one-interior jobs (One.lean, General.lean leaves)

function ffr(B, k, sw, p) {
  const x = (k[0] ? sub(B.x0 + B.w, p[0] + 1) : sub(p[0], B.x0));
  const y = (k[1] ? sub(B.y0 + B.h, p[1] + 1) : sub(p[1], B.y0));
  return (sw ? [y, x] : [x, y]);
}

function fto(B, k, sw, q) {
  const x = (sw ? q[1] : q[0]);
  const y = (sw ? q[0] : q[1]);
  return [(k[0] ? sub(B.x0 + B.w, x + 1) : B.x0 + x), (k[1] ? sub(B.y0 + B.h, y + 1) : B.y0 + y)];
}

const fU = (B, sw) => (sw ? B.h : B.w);
const fV = (B, sw) => (sw ? B.w : B.h);

function nearK(B, p) {
  for (const k of CORNERS) { if (nearC(B, k, p)) { return k; } }
  return null;
}

const cGo = (B, a, b) => (inv1(B, a, b) ? stPath(B, a, b) : null);

function rangeF(n, f) {
  const out = [];
  for (let c = 0; c < n; c++) { if (f(c)) { out.push(c); } }
  return out;
}

function midOut(L) {
  const out = [];
  for (let d = 0; d <= L; d++) { out.push(sub(half(L), d), half(L) + d + 1); }
  return out;
}

const midROrd = (L) => midOut(L).filter((c) => 4 <= c && c + 4 <= L && L <= 3 * c && 3 * c <= 2 * L);
const halfROrd = (L) => midOut(L).filter((c) => 4 <= c && c + 4 <= L && L <= 4 * c && 4 * c <= 3 * L);
const midREvenOrd = (L) => {
  const M = midROrd(L);
  return M.filter((c) => c % 2 === 0).concat(M.filter((c) => c % 2 === 1));
};
const pickC = (a, b, k) => (col(a) === k ? a : b);
const sLeaf = (U, V) => Math.max(U, V) <= 7 || (Math.max(U, V) <= 9 && Math.min(U, V) <= 7);
const zLeaf = (U, V) => Math.max(U, V) <= 7 || (Math.min(U, V) <= 7 && Math.max(U, V) <= 8);
const key5 = (a, b) => ((a[0] * 32 + a[1]) * 32 + b[0]) * 32 + b[1];

function zPorts(opp, w, h, pi, x, bit) {
  const c1 = (col(x) === col(pi) ? 1 - col(pi) : bit);
  const c2 = (col(x) === col(pi) ? 1 - col(pi) : sub(1, bit));
  return [pickC([sub(w, 1), 0], [sub(w, 1), 1], c1),
          (opp ? pickC([0, sub(h, 1)], [1, sub(h, 1)], c2) : pickC([sub(w, 1), sub(h, 1)], [sub(w, 1), sub(h, 2)], c2))];
}

const zJ = (t, pi, x, p1, p2) => [[pi, (t ? p2 : p1)], [(t ? p1 : p2), x]];

function zLeafT(opp, w, h, pi, x, p1, p2) {
  const e = lookup2((opp ? TAB.tabZo : TAB.tabZs), w * 32 + h, key5(pi, x));
  if (e === null) { return null; }
  const pp = zPorts(opp, w, h, pi, x, e[0]);
  if (!(eq(pp[0], p1) && eq(pp[1], p2))) { return null; }
  const t = e[1];
  const P1 = decode(e[2], pi, e[3]);
  const P2 = decode(sub(sub(w * h, e[2]), 2), (t ? p1 : p2), e[4]);
  return (coverB(boxO(w, h), zJ(t, pi, x, p1, p2), [P1, P2]) ? [P1, P2, t] : null);
}

function look5(w, h, a, b) {
  const v = lookup2(TAB.tabG, w * 32 + h, key5(a, b));
  if (v !== null) { return v[0]; }
  const u = lookup2(TAB.tabT, w * 32 + h, key5(a, b));
  return (u === null ? null : u[0]);
}

function leafRel(w, h, a, b) {
  if (a[1] * w + a[0] < b[1] * w + b[0]) { return omap(look5(w, h, a, b), (m) => decode(sub(w * h, 1), a, m)); }
  return omap(look5(w, h, b, a), (m) => rev(decode(sub(w * h, 1), b, m)));
}

function leafCandG(B, a, b) {
  if (B.h <= B.w) { return omap(leafRel(B.w, B.h, toO(B, a), toO(B, b)), (P) => P.map(tr([B.x0, B.y0]))); }
  return omap(leafRel(B.h, B.w, swap(toO(B, a)), swap(toO(B, b))), (P) => P.map((p) => [p[1] + B.x0, p[0] + B.y0]));
}

const leafG = (B, a, b) => omap(leafCandG(B, a, b), (P) => (coverB(B, [[a, b]], [P]) ? P : null));

function sValid(U, V, pi, x, s) {
  const ne = (p) => !eq(x, p);
  switch (s.k) {
    case 'sep': {
      const c = s.c, j = s.j;
      return c <= x[0] && shapeOK(box(0, 0, c, V)) && shapeOK(box(c, 0, sub(U, c), V)) && !eq([c, j], x) &&
        compat(box(0, 0, c, V), pi, [sub(c, 1), j]) && compat(box(c, 0, sub(U, c), V), [c, j], x);
    }
    case 'zoom': {
      const c = s.c, r = s.r;
      return x[0] < c && x[1] < r && shapeOK(box(0, 0, c, r)) && shapeOK(box(c, 0, sub(U, c), V)) &&
        shapeOK(box(0, r, c, sub(V, r))) && evenB(box(0, 0, c, r)) &&
        (!evenB(boxO(U, V)) || (evenB(box(c, 0, sub(U, c), V)) && evenB(box(0, r, c, sub(V, r))))) &&
        ne([sub(c, 1), 0]) && ne([sub(c, 1), 1]) && ne([0, sub(r, 1)]) && ne([1, sub(r, 1)]);
    }
    case 'lsplit': {
      const c = s.c, r = s.r, a = s.a, b = s.b;
      const yb = sub(sub(V, 1), b);
      return x[0] < c && r <= x[1] && shapeOK(box(0, 0, c, r)) && shapeOK(box(c, 0, sub(U, c), V)) &&
        shapeOK(box(0, r, c, sub(V, r))) && !eq([sub(c, 1), yb], x) &&
        compat(box(0, 0, c, r), pi, [sub(c, 1), a]) && compat(box(c, 0, sub(U, c), V), [c, a], [c, yb]) &&
        compat(box(0, r, c, sub(V, r)), [sub(c, 1), yb], x);
    }
    default: {
      const c = s.c;
      return x[0] < c && zLeaf(c, V) && shapeOK(box(0, 0, c, V)) && shapeOK(box(c, 0, sub(U, c), V)) &&
        evenB(box(0, 0, c, V)) && (!evenB(boxO(U, V)) || evenB(box(c, 0, sub(U, c), V))) &&
        ne([sub(c, 1), 0]) && ne([sub(c, 1), 1]) && ne([sub(c, 1), sub(V, 1)]) && ne([sub(c, 1), sub(V, 2)]);
    }
  }
}

function sepC(U, V, R) {
  const out = [];
  for (const c of R(U)) { for (const j of [0, 1, sub(V, 1), sub(V, 2)]) { out.push({ k: 'sep', c, j }); } }
  return out;
}

function zoomCOrd(U, V) {
  const out = [];
  for (const c of midROrd(U)) { for (const r of midROrd(V)) { out.push({ k: 'zoom', c, r }); } }
  return out;
}

function lsplitCOrd(U, V) {
  const out = [];
  for (const c of midREvenOrd(U)) {
    for (const r of midROrd(V)) {
      for (const ab of [[0, 0], [0, 1], [1, 0], [1, 1]]) { out.push({ k: 'lsplit', c, r, a: ab[0], b: ab[1] }); }
    }
  }
  return out;
}

const uturnC = (U) => rangeF(U + 1, (c) => 4 <= c).map((c) => ({ k: 'uturn', c }));

function sCandsOrd(U, V) {
  const tag = (o) => (L) => L.map((s) => [o, s]);
  const F = tag(false), T = tag(true);
  const sepM_F = F(sepC(U, V, midROrd)), sepM_T = T(sepC(V, U, midROrd));
  const z_F = F(zoomCOrd(U, V)), z_T = T(zoomCOrd(V, U));
  const ls_F = F(lsplitCOrd(U, V)), ls_T = T(lsplitCOrd(V, U));
  const u_F = F(uturnC(U)), u_T = T(uturnC(V));
  const sepH_F = F(sepC(U, V, halfROrd)), sepH_T = T(sepC(V, U, halfROrd));
  if (2 * Math.max(U, V) <= 3 * Math.min(U, V)) {
    if (U < V) { return [].concat(ls_F, ls_T, sepM_T, sepM_F, z_T, z_F, u_F, u_T, sepH_F, sepH_T); }
    return [].concat(ls_T, ls_F, sepM_F, sepM_T, z_F, z_T, u_F, u_T, sepH_F, sepH_T);
  }
  if (U < V) { return [].concat(sepM_T, sepM_F, z_T, z_F, ls_T, ls_F, u_T, u_F, sepH_T, sepH_F); }
  return [].concat(sepM_F, sepM_T, z_F, z_T, ls_F, ls_T, u_F, u_T, sepH_F, sepH_T);
}

function sPlan(U, V, pi, x) {
  for (const os of sCandsOrd(U, V)) {
    const ok = (os[0] ? sValid(V, U, swap(pi), swap(x), os[1]) : sValid(U, V, pi, x, os[1]));
    if (ok) { return os; }
  }
  return null;
}

const zbG1 = (c, a) => pickC([c, 0], [c, 1], a);
const zbG2 = (U, V, c, a) => pickC([c, sub(V, 1)], [c, sub(V, 2)], (evenB(box(c, 0, sub(U, c), V)) ? 1 - a : a));

function zbH2(U, V, c, r, a) {
  const q = col([sub(c, 1), zbG2(U, V, c, a)[1]]);
  return pickC([0, r], [1, r], (evenB(box(0, r, c, sub(V, r))) ? 1 - q : q));
}

function sZoomBit(goZ, U, V, pi, x, c, r, a) {
  const g1 = zbG1(c, a), g2 = zbG2(U, V, c, a), h2 = zbH2(U, V, c, r, a);
  const PR = cGo(box(c, 0, sub(U, c), V), g1, g2);
  if (PR === null) { return null; }
  const PT = cGo(box(0, r, c, sub(V, r)), [sub(c, 1), g2[1]], h2);
  if (PT === null) { return null; }
  return omap(goZ(box(0, 0, c, r), pi, x, [sub(c, 1), g1[1]], [h2[0], sub(r, 1)]), (z) =>
    (z[2] ? z[0].concat(rev(PT), rev(PR), z[1]) : z[0].concat(PR, PT, z[1])));
}

function sUturnBit(U, V, pi, x, c, a) {
  const g1 = zbG1(c, a), g2 = zbG2(U, V, c, a);
  const PR = cGo(box(c, 0, sub(U, c), V), g1, g2);
  if (PR === null) { return null; }
  return omap(zLeafT(false, c, V, pi, x, [sub(c, 1), g1[1]], [sub(c, 1), g2[1]]), (z) =>
    (z[2] ? z[0].concat(rev(PR), z[1]) : z[0].concat(PR, z[1])));
}

function sRun(go, goZ, U, V, pi, x, s) {
  switch (s.k) {
    case 'sep': {
      const P = cGo(box(0, 0, s.c, V), pi, [sub(s.c, 1), s.j]);
      if (P === null) { return null; }
      return omap(go(box(s.c, 0, sub(U, s.c), V), [s.c, s.j], x), (Q) => P.concat(Q));
    }
    case 'zoom':
      return orElse(sZoomBit(goZ, U, V, pi, x, s.c, s.r, 0), () => sZoomBit(goZ, U, V, pi, x, s.c, s.r, 1));
    case 'lsplit': {
      const c = s.c, r = s.r, yb = sub(sub(V, 1), s.b);
      const P1 = cGo(box(0, 0, c, r), pi, [sub(c, 1), s.a]);
      if (P1 === null) { return null; }
      const P2 = cGo(box(c, 0, sub(U, c), V), [c, s.a], [c, yb]);
      if (P2 === null) { return null; }
      return omap(go(box(0, r, c, sub(V, r)), [sub(c, 1), yb], x), (P3) => P1.concat(P2, P3));
    }
    default:
      return orElse(sUturnBit(U, V, pi, x, s.c, 0), () => sUturnBit(U, V, pi, x, s.c, 1));
  }
}

function sCan(go, goZ, U, V, pi, x) {
  if (sLeaf(U, V)) { return leafG(boxO(U, V), pi, x); }
  const p = sPlan(U, V, pi, x);
  if (p === null) { return null; }
  if (!p[0]) { return sRun(go, goZ, U, V, pi, x, p[1]); }
  return omap(sRun(go, goZ, V, U, swap(pi), swap(x), p[1]), (P) => P.map(swap));
}

function sStep(go, goZ, B, pi, x) {
  if (!mem(B, x)) { return null; }
  if (inv1(B, pi, x)) { return stPath(B, pi, x); }
  const k = nearK(B, pi);
  if (k === null) { return null; }
  return omap(sCan(go, goZ, B.w, B.h, ffr(B, k, false, pi), ffr(B, k, false, x)), (P) => P.map((q) => fto(B, k, false, q)));
}

const zWide = (U, V) => 3 * V < 2 * U || V < 8;

function zValid(U, V, x, s) {
  const ne = (p) => !eq(x, p);
  switch (s.k) {
    case 'hsplit':
      return !zWide(U, V) && s.r <= x[1] && evenB(box(0, 0, U, s.r)) && shapeOK(box(0, 0, U, s.r)) &&
        shapeOK(box(0, s.r, U, sub(V, s.r)));
    case 'vsplit':
      return s.c <= x[0] && evenB(box(0, 0, s.c, V)) && shapeOK(box(0, 0, s.c, V)) && shapeOK(box(s.c, 0, sub(U, s.c), V));
    case 'zoom': {
      const c = s.c, r = s.r;
      return !zWide(U, V) && x[0] < c && x[1] < r && shapeOK(box(0, 0, c, r)) &&
        shapeOK(box(c, 0, sub(U, c), V)) && shapeOK(box(0, r, c, sub(V, r))) && evenB(box(0, 0, c, r)) &&
        evenB(box(c, 0, sub(U, c), V)) && evenB(box(0, r, c, sub(V, r))) &&
        ne([sub(c, 1), 0]) && ne([sub(c, 1), 1]) && ne([0, sub(r, 1)]) && ne([1, sub(r, 1)]);
    }
    case 'vpeel': {
      const c = s.c;
      return x[0] < c && shapeOK(box(0, 0, c, V)) && shapeOK(box(c, 0, sub(U, c), V)) &&
        evenB(box(0, 0, c, V)) && evenB(box(c, 0, sub(U, c), V)) && ne([sub(c, 1), 0]) && ne([sub(c, 1), 1]);
    }
    default: {
      const r = s.r;
      return !zWide(U, V) && x[1] < r && shapeOK(box(0, 0, U, r)) && shapeOK(box(0, r, U, sub(V, r))) &&
        evenB(box(0, 0, U, r)) && evenB(box(0, r, U, sub(V, r))) && ne([0, sub(r, 1)]) && ne([1, sub(r, 1)]);
    }
  }
}

function zCandsOrd(U, V) {
  const out = [];
  for (const r of midROrd(V)) { out.push({ k: 'hsplit', r }); }
  for (const c of midROrd(U)) { out.push({ k: 'vsplit', c }); }
  for (const c of midROrd(U)) { for (const r of midROrd(V)) { out.push({ k: 'zoom', c, r }); } }
  for (const c of midROrd(U)) { out.push({ k: 'vpeel', c }); }
  for (const r of midROrd(V)) { out.push({ k: 'hpeel', r }); }
  return out;
}

function zPlan(U, V, x) {
  for (const s of zCandsOrd(U, V)) { if (zValid(U, V, x, s)) { return s; } }
  return null;
}

function zRun(go, goZ, U, V, pi, x, E1, E2, s) {
  switch (s.k) {
    case 'hsplit': {
      const A = cGo(box(0, 0, U, s.r), pi, E1);
      if (A === null) { return null; }
      return omap(go(box(0, s.r, U, sub(V, s.r)), E2, x), (P) => [A, P, false]);
    }
    case 'vsplit': {
      const A = cGo(box(0, 0, s.c, V), pi, E2);
      if (A === null) { return null; }
      return omap(go(box(s.c, 0, sub(U, s.c), V), E1, x), (P) => [A, P, true]);
    }
    case 'zoom': {
      const c = s.c, r = s.r;
      const f1 = pickC([sub(c, 1), 0], [sub(c, 1), 1], col(E1));
      const f2 = pickC([0, sub(r, 1)], [1, sub(r, 1)], col(E2));
      const PR = cGo(box(c, 0, sub(U, c), V), [c, f1[1]], E1);
      if (PR === null) { return null; }
      const PT = cGo(box(0, r, c, sub(V, r)), E2, [f2[0], r]);
      if (PT === null) { return null; }
      return omap(goZ(box(0, 0, c, r), pi, x, f1, f2), (z) =>
        (z[2] ? [z[0].concat(rev(PT)), rev(PR).concat(z[1]), true] : [z[0].concat(PR), PT.concat(z[1]), false]));
    }
    case 'vpeel': {
      const c = s.c;
      const f1 = pickC([sub(c, 1), 0], [sub(c, 1), 1], col(E1));
      const PR = cGo(box(c, 0, sub(U, c), V), [c, f1[1]], E1);
      if (PR === null) { return null; }
      return omap(goZ(box(0, 0, c, V), pi, x, f1, E2), (z) =>
        (z[2] ? [z[0], rev(PR).concat(z[1]), true] : [z[0].concat(PR), z[1], false]));
    }
    default: {
      const r = s.r;
      const f2 = pickC([0, sub(r, 1)], [1, sub(r, 1)], col(E2));
      const PT = cGo(box(0, r, U, sub(V, r)), E2, [f2[0], r]);
      if (PT === null) { return null; }
      return omap(goZ(box(0, 0, U, r), pi, x, E1, f2), (z) =>
        (z[2] ? [z[0].concat(rev(PT)), z[1], true] : [z[0], PT.concat(z[1]), false]));
    }
  }
}

function zCan(go, goZ, U, V, pi, x, E1, E2) {
  if (zLeaf(U, V)) { return zLeafT(true, U, V, pi, x, E1, E2); }
  const s = zPlan(U, V, x);
  if (s === null) { return null; }
  return zRun(go, goZ, U, V, pi, x, E1, E2, s);
}

function zStep(go, goZ, Q, pi, x, e1, e2) {
  if (!(mem(Q, x) && mem(Q, e1) && mem(Q, e2))) { return null; }
  const k = nearK(Q, pi);
  if (k === null) { return null; }
  const sw = Q.w < Q.h;
  const U = fU(Q, sw), V = fV(Q, sw);
  const a = ffr(Q, k, sw, e1), b = ffr(Q, k, sw, e2);
  const g = (P) => P.map((q) => fto(Q, k, sw, q));
  const pi1 = ffr(Q, k, sw, pi), x1 = ffr(Q, k, sw, x);
  if (a[0] + 1 === U && a[1] <= 1 && b[1] + 1 === V && b[0] <= 1) {
    return omap(zCan(go, goZ, U, V, pi1, x1, a, b), (z) => [g(z[0]), g(z[1]), z[2]]);
  }
  if (b[0] + 1 === U && b[1] <= 1 && a[1] + 1 === V && a[0] <= 1) {
    return omap(zCan(go, goZ, U, V, pi1, x1, b, a), (z) => [g(z[0]), g(z[1]), !z[2]]);
  }
  return null;
}

function sGo(n) {
  return (B, pi, x) => (n === 0 ? null : sStep(sGo(n - 1), zGo(n - 1), B, pi, x));
}

function zGo(n) {
  return (Q, pi, x, e1, e2) => (n === 0 ? null : zStep(sGo(n - 1), zGo(n - 1), Q, pi, x, e1, e2));
}

const onePath = (B, pi, x) => sGo(B.w + B.h)(B, pi, x);

// ---------------------------------------------------------------------------
// Two-path jobs (Two.lean)

function cutsM(L) {
  const out = [];
  for (let d = 0; d <= L; d++) {
    for (const c of [sub(half(L), d), half(L) + d + 1]) {
      if (4 <= c && c + 4 <= L && L <= 3 * c && 3 * c <= 2 * L) { out.push(c); }
    }
  }
  return out;
}

const wB1 = (lp, V) => (lp ? [0, sub(V, 2)] : [1, sub(V, 1)]);
const trapAt = (c, s, t) => adj(s, c) && adj(t, c);

function wInf(lp, U, V, s, t) {
  const S = [[1, 0], [0, 1], [2, 1], [1, 2]];
  return lp === false && U === 4 && V === 4 && S.some((p) => eq(s, p)) && S.some((p) => eq(t, p));
}

const loEnd = (lo, s, t) => (lo ? s : t);

function wValid(lp, U, V, s, t, w) {
  switch (w.k) {
    case 'sepx': {
      const c = w.c, lo = s[0] < c;
      return (lo === (c <= t[0])) && shapeOK(box(0, 0, c, V)) && shapeOK(box(c, 0, sub(U, c), V)) &&
        (evenB(box(0, 0, c, V)) || col(loEnd(lo, s, t)) === 0) &&
        (evenB(box(c, 0, sub(U, c), V)) || col(loEnd(lo, t, s)) === c % 2);
    }
    case 'sepy': {
      const r = w.r, lo = s[1] < r;
      return (lo === (r <= t[1])) && shapeOK(box(0, 0, U, r)) && shapeOK(box(0, r, U, sub(V, r))) &&
        (evenB(box(0, 0, U, r)) || col(loEnd(lo, s, t)) === 0) &&
        (evenB(box(0, r, U, sub(V, r))) || col(loEnd(lo, t, s)) === r % 2);
    }
    case 'peelx': {
      const c = w.c;
      if (!((c <= s[0]) === (c <= t[0]) && shapeOK(box(0, 0, c, V)) && shapeOK(box(c, 0, sub(U, c), V)) &&
            evenB(box(0, 0, c, V)) && evenB(box(c, 0, sub(U, c), V)))) { return false; }
      if (c <= s[0]) {
        const P = [[c, sub(V, 1)], [c, sub(V, 2)]];
        return !P.some((p) => eq(s, p) || eq(t, p)) && !trapAt([c, 0], s, t);
      }
      const P = [[sub(c, 1), 0], [sub(c, 1), 1]];
      return !P.some((p) => eq(s, p) || eq(t, p)) && !trapAt([sub(c, 1), sub(V, 1)], s, t) && !wInf(lp, c, V, s, t);
    }
    default: {
      const r = w.r;
      if (!((r <= s[1]) === (r <= t[1]) && shapeOK(box(0, 0, U, r)) && shapeOK(box(0, r, U, sub(V, r))) &&
            evenB(box(0, 0, U, r)) && evenB(box(0, r, U, sub(V, r))))) { return false; }
      if (r <= s[1]) {
        const P = [[sub(U, 1), r], [sub(U, 2), r]];
        return !P.some((p) => eq(s, p) || eq(t, p)) && !trapAt([0, r], s, t) &&
          (lp !== true || !wInf(false, U, sub(V, r), [sub(sub(U, 1), s[0]), sub(sub(V, 1), s[1])],
                                                      [sub(sub(U, 1), t[0]), sub(sub(V, 1), t[1])]));
      }
      const P = [[0, sub(r, 1)], [1, sub(r, 1)]];
      return !P.some((p) => eq(s, p) || eq(t, p)) && !trapAt([sub(U, 1), sub(r, 1)], s, t) && !wInf(false, U, r, s, t);
    }
  }
}

function wYFirst(U, V, s, t) {
  return 3 * V > 4 * U || (3 * U <= 4 * V && sub(s[1], t[1]) + sub(t[1], s[1]) > sub(s[0], t[0]) + sub(t[0], s[0]));
}

function wPlan(lp, U, V, s, t) {
  const sx = cutsM(U).map((c) => ({ k: 'sepx', c })), sy = cutsM(V).map((r) => ({ k: 'sepy', r }));
  const px = cutsM(U).map((c) => ({ k: 'peelx', c })), py = cutsM(V).map((r) => ({ k: 'peely', r }));
  const cand = (wYFirst(U, V, s, t) ? [].concat(sy, sx, py, px) : [].concat(sx, sy, px, py));
  for (const w of cand) { if (wValid(lp, U, V, s, t, w)) { return w; } }
  return null;
}

const wSmall = (U, V) => Math.min(U, V) <= 9 && Math.max(U, V) <= 27;
const wRow = (lp, U, V, a, b) => lookup2(TAB.tabW, (lp ? 4096 : 0) + U * 64 + V, key5(a, b));
const wChk = (U, V, a, b, pa, pb, z) => (coverB(boxO(U, V), zJ(z[2], a, b, pa, pb), [z[0], z[1]]) ? z : null);

function wTabE(U, V, a, b, pa, pb, e) {
  // e = [bitA, bitB, flag, n1, m1, m2]
  return wChk(U, V, a, b, pa, pb, [decode(e[3], a, e[4]), decode(sub(sub(U * V, e[3]), 2), (e[2] ? pa : pb), e[5]), e[2]]);
}

const wTab1 = (lp, U, V, a, b, pa, pb) => omap(wRow(lp, U, V, a, b), (e) => wTabE(U, V, a, b, pa, pb, e));

function wTabT(lp, U, V, s, t, pa, pb) {
  if (key5(t, s) < key5(s, t)) { return omap(wTab1(lp, U, V, t, s, pa, pb), (z) => [rev(z[1]), rev(z[0]), !z[2]]); }
  return wTab1(lp, U, V, s, t, pa, pb);
}

function wGuard(lp, U, V, s, t, pa, pb) {
  return mem(boxO(U, V), s) && mem(boxO(U, V), t) && (eq(pa, [sub(U, 1), 0]) || eq(pa, [sub(U, 1), 1])) &&
    (eq(pb, [0, sub(V, 1)]) || eq(pb, wB1(lp, V)));
}

function oneJob(B, p, e, toP) {
  if (!compat(B, p, e)) { return null; }
  return omap(onePath(B, p, e), (P) => (toP ? rev(P) : P));
}

const wBack = (g, z) => [z[0].map(g), z[1].map(g), z[2]];

function wRun(goW, lp, U, V, s, t, pa, pb, w) {
  switch (w.k) {
    case 'sepx': {
      const c = w.c;
      if (s[0] < c) {
        const P1 = oneJob(box(0, 0, c, V), pb, s, true);
        if (P1 === null) { return null; }
        return omap(oneJob(box(c, 0, sub(U, c), V), pa, t, false), (P2) => [P1, P2, true]);
      }
      const P1 = oneJob(box(c, 0, sub(U, c), V), pa, s, true);
      if (P1 === null) { return null; }
      return omap(oneJob(box(0, 0, c, V), pb, t, false), (P2) => [P1, P2, false]);
    }
    case 'sepy': {
      const r = w.r;
      if (s[1] < r) {
        const P1 = oneJob(box(0, 0, U, r), pa, s, true);
        if (P1 === null) { return null; }
        return omap(oneJob(box(0, r, U, sub(V, r)), pb, t, false), (P2) => [P1, P2, false]);
      }
      const P1 = oneJob(box(0, r, U, sub(V, r)), pb, s, true);
      if (P1 === null) { return null; }
      return omap(oneJob(box(0, 0, U, r), pa, t, false), (P2) => [P1, P2, true]);
    }
    case 'peelx': {
      const c = w.c;
      if (c <= s[0]) {
        const np = pickC([c, sub(V, 1)], [c, sub(V, 2)], col(pb));
        const jc = [sub(c, 1), np[1]];
        const PR = cGo(box(0, 0, c, V), pb, jc);
        if (PR === null) { return null; }
        return omap(goW(true, sub(U, c), V, [sub(s[0], c), s[1]], [sub(t[0], c), t[1]], [sub(sub(U, c), 1), pa[1]], [0, np[1]]),
          (z) => {
            const z1 = wBack(tr([c, 0]), z);
            return (z1[2] ? [z1[0].concat(rev(PR)), z1[1], true] : [z1[0], PR.concat(z1[1]), false]);
          });
      }
      const np = pickC([sub(c, 1), 0], [sub(c, 1), 1], col(pa));
      const jc = [c, np[1]];
      const PR = cGo(box(c, 0, sub(U, c), V), pa, jc);
      if (PR === null) { return null; }
      return omap(goW(lp, c, V, s, t, np, pb), (z) =>
        (z[2] ? [z[0], PR.concat(z[1]), true] : [z[0].concat(rev(PR)), z[1], false]));
    }
    default: {
      const r = w.r;
      if (r <= s[1]) {
        const np = pickC([sub(U, 1), r], [sub(U, 2), r], col(pa));
        const jc = [np[0], sub(r, 1)];
        const PR = cGo(box(0, 0, U, r), pa, jc);
        if (PR === null) { return null; }
        const Q = box(0, r, U, sub(V, r));
        const k = [lp, lp];
        const sw = !lp;
        const f = (p) => ffr(Q, k, sw, p);
        return omap(goW(!lp, fU(Q, sw), fV(Q, sw), f(s), f(t), f(pb), f(np)), (z) => {
          const z1 = wBack((q) => fto(Q, k, sw, q), z);
          return (z1[2] ? [z1[0].concat(rev(PR)), z1[1], false] : [z1[0], PR.concat(z1[1]), true]);
        });
      }
      const np = pickC([0, sub(r, 1)], [1, sub(r, 1)], col(pb));
      const jc = [np[0], r];
      const PR = cGo(box(0, r, U, sub(V, r)), pb, jc);
      if (PR === null) { return null; }
      return omap(goW(false, U, r, s, t, pa, np), (z) =>
        (z[2] ? [z[0].concat(rev(PR)), z[1], true] : [z[0], PR.concat(z[1]), false]));
    }
  }
}

function wCan(goW, lp, U, V, s, t, pa, pb) {
  if (!wGuard(lp, U, V, s, t, pa, pb)) { return null; }
  const z = (wSmall(U, V) ? wTabT(lp, U, V, s, t, pa, pb) : null);
  if (z !== null) { return z; }
  if (zLeaf(U, V)) { return null; }
  const w = wPlan(lp, U, V, s, t);
  if (w === null) { return null; }
  return wRun(goW, lp, U, V, s, t, pa, pb, w);
}

function wGo(n) {
  return (lp, U, V, s, t, pa, pb) => (n === 0 ? null : wCan(wGo(n - 1), lp, U, V, s, t, pa, pb));
}

// ---------------------------------------------------------------------------
// Both ends interior, one path (TwoT.lean)

function tSep(U, V, s, t, c, j) {
  if (s[0] < c && c <= t[0]) {
    const P1 = oneJob(box(0, 0, c, V), [sub(c, 1), j], s, true);
    if (P1 === null) { return null; }
    return omap(oneJob(box(c, 0, sub(U, c), V), [c, j], t, false), (P2) => P1.concat(P2));
  }
  if (t[0] < c && c <= s[0]) {
    const P1 = oneJob(box(c, 0, sub(U, c), V), [c, j], s, true);
    if (P1 === null) { return null; }
    return omap(oneJob(box(0, 0, c, V), [sub(c, 1), j], t, false), (P2) => P1.concat(P2));
  }
  return null;
}

function tZoom(n, U, V, s, t, c, r, sp, a) {
  if (!(s[0] < c && s[1] < r && t[0] < c && t[1] < r)) { return null; }
  if (sp === false) {
    const R1 = box(c, 0, sub(U, c), V);
    const R2 = box(0, r, c, sub(V, r));
    const pa = pickC([sub(c, 1), 0], [sub(c, 1), 1], (a ? 0 : 1));
    const j1 = [c, pa[1]];
    const g = pickC([c, sub(V, 1)], [c, sub(V, 2)], (evenB(R1) ? 1 - col(j1) : col(j1)));
    const h1 = [sub(c, 1), g[1]];
    const j2 = pickC([0, r], [1, r], (evenB(R2) ? 1 - col(h1) : col(h1)));
    const pb = [j2[0], sub(r, 1)];
    const P1 = cGo(R1, j1, g);
    if (P1 === null) { return null; }
    const P2 = cGo(R2, h1, j2);
    if (P2 === null) { return null; }
    return omap(wGo(n)(false, c, r, s, t, pa, pb), (z) =>
      (z[2] ? z[0].concat(rev(P2), rev(P1), z[1]) : z[0].concat(P1, P2, z[1])));
  }
  const R1 = box(0, r, U, sub(V, r));
  const R2 = box(c, 0, sub(U, c), r);
  const pb = pickC([0, sub(r, 1)], [1, sub(r, 1)], (a ? 0 : 1));
  const j1 = [pb[0], r];
  const g = pickC([sub(U, 1), r], [sub(U, 2), r], (evenB(R1) ? 1 - col(j1) : col(j1)));
  const h1 = [g[0], sub(r, 1)];
  const j2 = pickC([c, 0], [c, 1], (evenB(R2) ? 1 - col(h1) : col(h1)));
  const pa = [sub(c, 1), j2[1]];
  const P1 = cGo(R1, j1, g);
  if (P1 === null) { return null; }
  const P2 = cGo(R2, h1, j2);
  if (P2 === null) { return null; }
  return omap(wGo(n)(false, c, r, s, t, pa, pb), (z) =>
    (z[2] ? z[0].concat(P1, P2, z[1]) : z[0].concat(rev(P2), rev(P1), z[1])));
}

function tUturn(U, V, s, t, c, r, a) {
  if (!(c <= s[0] && c <= t[0])) { return null; }
  const Rs = box(0, 0, c, V);
  const m0 = pickC([c, 0], [c, 1], (a ? 0 : 1));
  const k0 = [sub(c, 1), m0[1]];
  const k1 = pickC([sub(c, 1), sub(V, 1)], [sub(c, 1), sub(V, 2)], (evenB(Rs) ? 1 - col(k0) : col(k0)));
  const m1 = [c, k1[1]];
  const B0 = box(c, 0, sub(U, c), r);
  const B1 = box(c, r, sub(U, c), sub(V, r));
  const PC = cGo(Rs, k0, k1);
  if (PC === null) { return null; }
  if (s[1] < r && r <= t[1]) {
    const P0 = oneJob(B0, m0, s, true);
    if (P0 === null) { return null; }
    return omap(oneJob(B1, m1, t, false), (P1) => P0.concat(PC, P1));
  }
  if (t[1] < r && r <= s[1]) {
    const P1 = oneJob(B1, m1, s, true);
    if (P1 === null) { return null; }
    return omap(oneJob(B0, m0, t, false), (P0) => P1.concat(rev(PC), P0));
  }
  return null;
}

function tRun(n, U, V, s, t, st) {
  const k = st.fk, sw = st.fsw;
  const B = boxO(U, V);
  const s1 = ffr(B, k, sw, s), t1 = ffr(B, k, sw, t);
  const U1 = fU(B, sw), V1 = fV(B, sw);
  let res;
  if      (st.k === 'sep')  { res = tSep(U1, V1, s1, t1, st.c, st.j); }
  else if (st.k === 'zoom') { res = tZoom(n, U1, V1, s1, t1, st.c, st.r, st.sp, st.a); }
  else                      { res = tUturn(U1, V1, s1, t1, st.c, st.r, st.a); }
  return omap(res, (P) => P.map((q) => fto(B, k, sw, q)));
}

const tCutsOrd = (L) => midOut(L).filter((c) => 4 <= c && c + 4 <= L);

const tCutsCenterGood = (L, W) => midOut(L).filter((c) =>
  4 <= c && c + 4 <= L && 3 * L <= 8 * c && 8 * c <= 5 * L &&
  shapeOK(box(0, 0, c, W)) && shapeOK(box(0, 0, sub(L, c), W)));

const tCutsOtherGood = (L, W) => midOut(L).filter((c) =>
  4 <= c && c + 4 <= L && !(3 * L <= 8 * c && 8 * c <= 5 * L) &&
  shapeOK(box(0, 0, c, W)) && shapeOK(box(0, 0, sub(L, c), W)));

const tCutsThin = (L, W) => midOut(L).filter((c) =>
  4 <= c && c + 4 <= L && !(shapeOK(box(0, 0, c, W)) && shapeOK(box(0, 0, sub(L, c), W))));

// The candidate steps in the order of `tCandsOrd`, generated lazily.
//
function* tCandsOrd(U, V, s, t) {
  const Ls = (sw) => (sw ? V : U);
  const Ws = (sw) => (sw ? U : V);
  let swOrder;
  if      (3 * U > 4 * V) { swOrder = [false, true]; }
  else if (3 * V > 4 * U) { swOrder = [true, false]; }
  else if (sub(s[1], t[1]) + sub(t[1], s[1]) > sub(s[0], t[0]) + sub(t[0], s[0])) { swOrder = [true, false]; }
  else                    { swOrder = [false, true]; }
  const spOrder = (V <= U ? [false, true] : [true, false]);
  const jOrder = (sw) => {
    const W = Ws(sw), pSum = (sw ? s[0] + t[0] : s[1] + t[1]);
    return (pSum < W ? [sub(W, 1), sub(W, 2), 0, 1] : [0, 1, sub(W, 1), sub(W, 2)]);
  };
  for (const sw of swOrder) {
    for (const c of tCutsCenterGood(Ls(sw), Ws(sw))) {
      for (const j of jOrder(sw)) { yield { k: 'sep', fk: [false, false], fsw: sw, c, j }; }
    }
  }
  for (const k of CORNERS) {
    for (const c of midROrd(U)) {
      for (const r of midROrd(V)) {
        if (!shapeOK(box(0, 0, c, r))) { continue; }
        for (const sp of spOrder) {
          for (const a of [false, true]) { yield { k: 'zoom', fk: k, fsw: false, c, r, sp, a }; }
        }
      }
    }
  }
  for (const sw of swOrder) {
    for (const c of tCutsOtherGood(Ls(sw), Ws(sw))) {
      for (const j of jOrder(sw)) { yield { k: 'sep', fk: [false, false], fsw: sw, c, j }; }
    }
  }
  for (const k of CORNERS) {
    for (const c of tCutsOrd(U)) {
      for (const r of tCutsOrd(V)) {
        for (const sp of spOrder) {
          for (const a of [false, true]) { yield { k: 'zoom', fk: k, fsw: false, c, r, sp, a }; }
        }
      }
    }
  }
  for (const sw of swOrder) {
    for (const c of tCutsThin(Ls(sw), Ws(sw))) {
      for (const j of jOrder(sw)) { yield { k: 'sep', fk: [false, false], fsw: sw, c, j }; }
    }
  }
  for (const sw of swOrder) {
    for (const k of CORNERS) {
      for (const c of tCutsOrd(Ls(sw))) {
        for (const r of tCutsOrd(Ws(sw))) {
          for (const a of [false, true]) { yield { k: 'uturn', fk: k, fsw: sw, c, r, a }; }
        }
      }
    }
  }
}

function tCan(U, V, s, t) {
  if (!(mem(boxO(U, V), s) && mem(boxO(U, V), t))) { return null; }
  for (const st of tCandsOrd(U, V, s, t)) {
    const r = tRun(U + V + 1, U, V, s, t, st);
    if (r !== null) { return r; }
  }
  return null;
}

// ---------------------------------------------------------------------------
// IPS paths (GridHam package, IPSCompute.lean)

function primeLookup(w, h, s, t) {
  const m = TAB.prime.get(w + ',' + h);
  if (m === undefined) { return []; }
  const P = m.get(s[0] + ',' + s[1] + ',' + t[0] + ',' + t[1]);
  return (P === undefined ? [] : P);
}

const notPrime = (w, h) => !((w <= 3 && h <= 3) || (w === 4 && h === 4) || (w === 4 && h === 5) || (w === 5 && h === 4));

function rChoice(sx, sy, h) {
  if ((sx + sy) % 2 === 0) { return 0; }
  return ((sx === 0 && sy === 1 && 1 < sub(h, 1)) ? 3 : 1);
}

// `colSeg c lo k`: column c from row lo + k down to row lo.
//
function colSeg(c, lo, k) {
  const out = [];
  for (let i = k; i >= 0; i--) { out.push([c, lo + i]); }
  return out;
}

const rightDetour = (w, h, y) =>
  colSeg(w, 0, y).concat(rev(colSeg(w + 1, 0, sub(h, 1))), colSeg(w, y + 1, sub(sub(h, 1), y + 1)));

function findColEdge(X, p) {
  for (let i = 0; i + 1 < p.length; i++) {
    if (p[i][0] === X && p[i + 1][0] === X) { return [p.slice(0, i), p[i], p[i + 1], p.slice(i + 2)]; }
  }
  return null;
}

function stripRightP(w, h, p) {
  const r = findColEdge(sub(w, 3), p);
  if (r === null) { return p; }
  const [l1, a, b, l2] = r;
  if (b[1] === a[1] + 1) { return l1.concat([a], rightDetour(sub(w, 2), h, a[1]), [b], l2); }
  return rev(rev(l2).concat([b], rightDetour(sub(w, 2), h, b[1]), [a], rev(l1)));
}

const reflectX = (w) => (v) => [sub(sub(w, 1), v[0]), v[1]];
const stripLeftP = (w, h, p) => stripRightP(w, h, p.map(reflectX(sub(w, 2)))).map(reflectX(w));
const shiftX = (d) => (v) => [v[0] + d, v[1]];

function ipsNorm(sol, w, h, s, t) {
  if (!notPrime(w, h)) { return primeLookup(w, h, s, t); }
  if (2 <= s[0]) { return stripLeftP(w, h, sol(sub(w, 2), h, [sub(s[0], 2), s[1]], [sub(t[0], 2), t[1]])); }
  if (t[0] + 2 < w) { return stripRightP(w, h, sol(sub(w, 2), h, s, t)); }
  const r = rChoice(s[0], s[1], h);
  return sol(2, h, s, [1, r]).concat(sol(sub(w, 2), h, [0, r], [sub(t[0], 2), t[1]]).map(shiftX(2)));
}

function ipsSolve(n, w, h, s, t) {
  if (n === 0) { return []; }
  const sol = (w1, h1, s1, t1) => ipsSolve(n - 1, w1, h1, s1, t1);
  if (h <= w) {
    return (s[0] <= t[0] ? ipsNorm(sol, w, h, s, t) : rev(ipsNorm(sol, w, h, t, s)));
  }
  const S = swap(s), T = swap(t);
  return (S[0] <= T[0] ? ipsNorm(sol, h, w, S, T) : rev(ipsNorm(sol, h, w, T, S))).map(swap);
}

const ipsPath = (w, h, s, t) => ipsSolve(w + h, w, h, s, t);
const ipsBox = (B, s, t) => ipsPath(B.w, B.h, [sub(s[0], B.x0), sub(s[1], B.y0)], [sub(t[0], B.x0), sub(t[1], B.y0)]).map(tr([B.x0, B.y0]));

// Acceptability (GridHam Defs.lean): colours, and the forbidden cases of
// Itai, Papadimitriou and Szwarcfiter for a side of at most 3.
//
function ipsAcceptable(w, h, s, t) {
  const par = (v) => (v[0] + v[1]) % 2;
  const cc = ((w * h) % 2 === 1 ? (par(s) === 0 && par(t) === 0) : (par(s) !== par(t)));
  const corner = (v) => eq(v, [0, 0]) || eq(v, [sub(w, 1), 0]) || eq(v, [0, sub(h, 1)]) || eq(v, [sub(w, 1), sub(h, 1)]);
  let forb = false;
  if (w === 1 || h === 1) {
    const isW = (w === 1);
    const bound = (isW ? h : w);
    const far = (isW ? [0, sub(bound, 1)] : [sub(bound, 1), 0]);
    forb = !((eq(s, [0, 0]) && eq(t, far)) || (eq(s, far) && eq(t, [0, 0])));
  }
  else if (w === 2 || h === 2) {
    forb = !corner(s) && !corner(t) && ((w === 2 && s[1] === t[1]) || (h === 2 && s[0] === t[0]));
  }
  else if (w === 3 || h === 3) {
    const isW = (w === 3);
    const oppDim = (isW ? h : w);
    if (oppDim % 2 === 0 && par(s) !== par(t)) {
      const c0 = (isW ? s[1] : s[0]), c1 = (isW ? t[1] : t[0]);
      const oppCoord = (isW ? s[0] : s[1]);
      const isGreater = c1 < c0;
      const distance = (isGreater ? c0 - c1 : c1 - c0);
      const distSat = (oppCoord === 1 ? distance > 0 : distance > 1);
      forb = distSat && ((isGreater && par(s) !== 1) || (!isGreater && par(s) !== 0));
    }
  }
  return cc && !forb;
}

// ---------------------------------------------------------------------------
// The rules' path (Path.lean)

function stgRules(B, s, t) {
  if (inv1(B, s, t)) { return stPath(B, s, t); }
  if (nearK(B, s) !== null) { return onePath(B, s, t); }
  if (nearK(B, t) !== null) { return omap(onePath(B, t, s), rev); }
  return omap(tCan(B.w, B.h, [sub(s[0], B.x0), sub(s[1], B.y0)], [sub(t[0], B.x0), sub(t[1], B.y0)]),
    (P) => P.map(tr([B.x0, B.y0])));
}

function stgPath(B, s, t) {
  const P = stgRules(B, s, t);
  return (P !== null ? P : ipsBox(B, s, t));
}

// ---------------------------------------------------------------------------
// Long boxes (Long.lean)

const lsw = (B) => B.h < B.w;
const clampN = (v, lo, hi) => Math.max(lo, Math.min(v, hi));
const abL = (U) => Math.max(8, Math.floor((U + 2) / 3));
const needC = (L, a) => (evenB(L) ? 1 - col(a) : (L.x0 + L.y0) % 2);

function lcCan(go, U, V, a, b) {
  if (V <= b[1] + 2) {
    const m = (U % 2 === 1 ? sub(half(V), half(V) % 2) : half(V));
    const L = box(0, 0, U, m);
    const jx = (b[0] <= 1 ? 0 : sub(U, 2));
    const j = pickC([jx, sub(m, 1)], [jx + 1, sub(m, 1)], needC(L, a));
    const P1 = go(L, a, j);
    if (P1 === null) { return null; }
    return omap(go(box(0, m, U, sub(V, m)), [j[0], m], b), (P2) => P1.concat(P2));
  }
  const c = (V % 2 === 1 ? sub(half(U), half(U) % 2) : half(U));
  const L = box(0, 0, c, V);
  const j = pickC([sub(c, 1), sub(V, 1)], [sub(c, 1), sub(V, 2)], needC(L, a));
  const P1 = go(L, a, j);
  if (P1 === null) { return null; }
  return omap(go(box(c, 0, sub(U, c), V), [c, j[1]], b), (P2) => P1.concat(P2));
}

function lcGo(n, B, a, b) {
  if (n === 0) { return null; }
  if (inv1(B, a, b)) { return stPath(B, a, b); }
  if (shapeOK(B)) { return null; }
  const k = nearK(B, a), kb = nearK(B, b);
  if (k === null || kb === null) { return null; }
  const sw = lsw(B);
  return omap(lcCan((B1, a1, b1) => lcGo(n - 1, B1, a1, b1), fU(B, sw), fV(B, sw), ffr(B, k, sw, a), ffr(B, k, sw, b)),
    (P) => P.map((q) => fto(B, k, sw, q)));
}

function wAt(n, M, k, sw, lp, s, t, pa, pb) {
  if (!(mem(M, s) && mem(M, t) && mem(M, pa) && mem(M, pb))) { return null; }
  const f = (p) => ffr(M, k, sw, p);
  return omap(wGo(n)(lp, fU(M, sw), fV(M, sw), f(s), f(t), f(pa), f(pb)), (z) => wBack((q) => fto(M, k, sw, q), z));
}

const ringJoin = (z, Q) => (z[2] ? z[0].concat(rev(Q), z[1]) : z[0].concat(Q, z[1]));

function ringO(n, W, ws, y0, H, V, s, t) {
  const M = box(0, y0, W, H);
  const S = box(W, y0, ws, sub(V, y0));
  const A = box(0, y0 + H, W, sub(sub(V, y0), H));
  if (!(4 <= W && 4 <= ws && 4 <= H && y0 + H + 4 <= V && shapeOK(M) && evenB(M))) { return null; }
  return findSome([[sub(W, 1), y0], [sub(W, 1), y0 + 1]], (pa) =>
    findSome([[0, sub(y0 + H, 1)], [1, sub(y0 + H, 1)]], (pb) => {
      const z = wAt(W + H + 1, M, [false, false], false, false, s, t, pa, pb);
      if (z === null) { return null; }
      return findSome([sub(V, 1), sub(V, 2)], (ry) => {
        const PS = lcGo(n, S, [W, pa[1]], [W, ry]);
        if (PS === null) { return null; }
        return omap(lcGo(n, A, [sub(W, 1), ry], [pb[0], y0 + H]), (PA) => ringJoin(z, PS.concat(PA)));
      });
    }));
}

function ringP(n, W, ws, a, H, V, s, t) {
  const M = box(0, a, W, H);
  const D = box(0, 0, W, a);
  const S = box(W, 0, ws, V);
  const A = box(0, a + H, W, sub(sub(V, a), H));
  if (!(4 <= W && 4 <= ws && 4 <= a && 4 <= H && a + H + 4 <= V && shapeOK(M) && evenB(M))) { return null; }
  return findSome([[sub(W, 1), sub(a + H, 1)], [sub(W, 2), sub(a + H, 1)]], (pa) =>
    findSome([[0, a], [1, a]], (pb) => {
      const z = wAt(W + H + 1, M, [true, false], true, true, s, t, pa, pb);
      if (z === null) { return null; }
      return findSome([0, 1], (dy) => findSome([sub(V, 1), sub(V, 2)], (sy) => {
        const PD = lcGo(n, D, [pb[0], sub(a, 1)], [sub(W, 1), dy]);
        if (PD === null) { return null; }
        const PS = lcGo(n, S, [W, dy], [W, sy]);
        if (PS === null) { return null; }
        return omap(lcGo(n, A, [sub(W, 1), sy], [pa[0], a + H]), (PA) => ringJoin(z, rev(PA).concat(rev(PS), rev(PD))));
      }));
    }));
}

const wsL = (U) => [half(U), half(U) + 1, Math.max(4, Math.floor(U / 4)), Math.max(4, Math.floor(U / 4)) + 1];

function lsCan(lc, ls, n, U, V, p, x) {
  const O = boxO(U, V);
  const mir = (q) => ffr(O, [true, false], false, q);
  if (!(mem(O, p) && mem(O, x))) { return null; }
  // 1. x next to a corner: a corner job
  //
  let r = (nearK(O, x) !== null ? lc(O, p, x) : null);
  if (r !== null) { return r; }
  // 2. a top part with x, a corner job below
  //
  r = findSome([3 * U, sub(3 * U, 1), sub(V, abL(U)), sub(sub(V, abL(U)), 1)], (ht) => {
    if (!(abL(U) <= sub(V, ht) && ht + 4 <= V && sub(V, ht) <= x[1] && ht <= 3 * U)) { return null; }
    const m = sub(V, ht);
    const L = box(0, 0, U, m);
    const j = pickC([sub(U, 1), sub(m, 1)], [sub(U, 2), sub(m, 1)], needC(L, p));
    const P1 = lc(L, p, j);
    if (P1 === null) { return null; }
    return omap(onePath(box(0, m, U, ht), [j[0], m], x), (P2) => P1.concat(P2));
  });
  if (r !== null) { return r; }
  // 3. a ring with p in the two-path box
  //
  r = findSome(wsL(U), (ws) => findSome([0, 1], (dh) => {
    const H = Math.max(x[1] + 1, sub(U, ws)) + dh;
    if (x[0] + ws < U && H <= 3 * sub(U, ws) && H + abL(U) <= V) { return ringO(n, sub(U, ws), ws, 0, H, V, p, x); }
    return null;
  }));
  if (r !== null) { return r; }
  // 4. a ring with a corner job below the two-path box, the strip away from x
  //
  {
    const m = (half(U) <= x[0]);
    const p1 = (m ? mir(p) : p);
    const x1 = (m ? mir(x) : x);
    const amin = Math.max(8, Math.floor((U + 2) / 3));
    r = findSome(wsL(U), (ws) => findSome([0, 1], (dh) => findSome([0, 1], (da) => {
      const H = sub(U, ws) + dh;
      const a = clampN(sub(x1[1], half(H)), amin, sub(sub(V, 4), H)) + da;
      if (!(a <= x1[1] && x1[1] < a + H && a + H + abL(U) <= V)) { return null; }
      return findSome([0, 1], (ex) => {
        const P0 = lc(box(0, 0, U, a), p1, [ex, sub(a, 1)]);
        if (P0 === null) { return null; }
        return omap(ringO(n, sub(U, ws), ws, a, H, V, [ex, a], x1), (P1) => P0.concat(P1));
      });
    })));
    r = omap(r, (P) => (m ? P.map(mir) : P));
    if (r !== null) { return r; }
  }
  // 5. a column split: a corner job up the left column, a one-interior job down the right
  //
  return findSome([half(U), half(U) + 1, sub(half(U), 1)], (c) => {
    if (!(c <= x[0] && 4 <= c && c + 4 <= U)) { return null; }
    const L = box(0, 0, c, V);
    const j = pickC([sub(c, 1), sub(V, 1)], [sub(c, 1), sub(V, 2)], needC(L, p));
    const P1 = lc(L, p, j);
    if (P1 === null) { return null; }
    return omap(ls(box(c, 0, sub(U, c), V), [c, j[1]], x), (P2) => P1.concat(P2));
  });
}

function lsGoW(n, B, p, x, inner) {
  if (n === 0) { return null; }
  if (shapeOK(B)) { return onePath(B, p, x); }
  if (!mem(B, x)) { return null; }
  const k = nearK(B, p);
  if (k === null) { return null; }
  const sw = lsw(B);
  const lc = (B1, a1, b1) => lcGo(n, B1, a1, b1);
  const ls = (inner ? (B1, p1, x1) => lsGoW(n - 1, B1, p1, x1, false) : () => null);
  return omap(lsCan(lc, ls, n, fU(B, sw), fV(B, sw), ffr(B, k, sw, p), ffr(B, k, sw, x)), (P) => P.map((q) => fto(B, k, sw, q)));
}

// `lsGo n`: `lsGoW n B p x true`; `lsGo1 n` (no column split) is
// `lsGoW n B p x false`.
//
const lsGo = (n, B, p, x) => lsGoW(n, B, p, x, true);

function ltSplit(n, U, V, s, t) {
  const lo = (s[1] <= t[1] ? s : t);
  const hi = (s[1] <= t[1] ? t : s);
  const m0 = clampN(half(V), lo[1] + 1, hi[1]);
  const r = findSome([m0, m0 + 1, sub(m0, 1)], (m) => {
    if (!(lo[1] < m && m <= hi[1] && abL(U) <= m && abL(U) <= sub(V, m))) { return null; }
    const L = box(0, 0, U, m);
    return findSome([0, sub(U, 2)], (jx) => {
      const j = pickC([jx, sub(m, 1)], [jx + 1, sub(m, 1)], needC(L, lo));
      const P1 = lsGo(n, L, j, lo);
      if (P1 === null) { return null; }
      return omap(lsGo(n, box(0, m, U, sub(V, m)), [j[0], m], hi), (P2) => rev(P1).concat(P2));
    });
  });
  return omap(r, (P) => (s[1] <= t[1] ? P : rev(P)));
}

function bandCan(n, U, V, s, t) {
  const l = Math.min(s[1], t[1]);
  const h = Math.max(s[1], t[1]);
  const ab = Math.max(8, Math.floor((U + 2) / 3));
  const H0 = Math.max(4, (l <= ab ? Math.max(h + 1, Math.floor(U / 3)) : Math.max(h - l + 1, Math.floor(U / 3))));
  return findSome([0, 1], (dh) => findSome([0, 1], (da) => {
    const H = H0 + dh;
    const a = (l <= ab ? 0 : clampN(sub(l, half(sub(H, h - l + 1))), ab, sub(sub(V, 4), H)) + da);
    if ((a === 0 && da === 1) || l < a || a + H <= h || V < a + H + abL(U)) { return null; }
    const cw = Math.max(4, Math.floor((H + 2) / 3));
    const bb = a + H;
    return findSome([0, 1], (d1) => findSome([0, 1], (d2) => {
      const c1 = Math.max(Math.max(s[0] + 1, cw), Math.min(Math.floor(U / 3), sub(t[0], cw))) + d1;
      if (a === 0) {
        if (d2 === 1 || t[0] < c1 || U < c1 + 4 || !shapeOK(box(0, 0, c1, H)) || !shapeOK(box(c1, 0, sub(U, c1), H))) {
          return null;
        }
        return findSome([0, 1], (u) => findSome([0, 1], (v) => {
          const P1 = onePath(box(0, 0, c1, H), [u, sub(H, 1)], s);
          if (P1 === null) { return null; }
          const P2 = lcGo(n, box(0, H, U, sub(V, H)), [u, H], [sub(sub(U, 1), v), H]);
          if (P2 === null) { return null; }
          return omap(onePath(box(c1, 0, sub(U, c1), H), [sub(sub(U, 1), v), sub(H, 1)], t), (P3) => rev(P1).concat(P2, P3));
        }));
      }
      const c2 = sub(Math.min(Math.min(t[0], sub(U, cw)), Math.max(sub(U, Math.floor(U / 3)), c1 + cw)), d2);
      if (c2 < c1 + cw || t[0] < c2 || !shapeOK(box(0, a, c1, H)) || !shapeOK(box(c1, a, sub(c2, c1), H)) ||
          !shapeOK(box(c2, a, sub(U, c2), H))) { return null; }
      return findSome([0, 1], (u) => findSome([0, 1], (v) => findSome([0, 1], (z) => findSome([0, 1], (y) => {
        const P1 = onePath(box(0, a, c1, H), [u, sub(bb, 1)], s);
        if (P1 === null) { return null; }
        const P2 = lsGo(n, box(0, bb, U, sub(V, bb)), [u, bb], [sub(sub(c2, 1), v), bb]);
        if (P2 === null) { return null; }
        const P3 = cGo(box(c1, a, sub(c2, c1), H), [sub(sub(c2, 1), v), sub(bb, 1)], [c1 + z, a]);
        if (P3 === null) { return null; }
        const P4 = lsGo(n, box(0, 0, U, a), [sub(sub(U, 1), y), sub(a, 1)], [c1 + z, sub(a, 1)]);
        if (P4 === null) { return null; }
        return omap(onePath(box(c2, a, sub(U, c2), H), [sub(sub(U, 1), y), a], t), (P5) =>
          rev(P1).concat(P2, P3, rev(P4), P5));
      }))));
    }));
  }));
}

function ringCan(n, U, V, s, t) {
  const l = Math.min(s[1], t[1]);
  const h = Math.max(s[1], t[1]);
  return findSome(wsL(U), (ws) => {
    const W = sub(U, ws);
    if (W <= s[0] || W <= t[0]) { return null; }
    const r = findSome([0, 1], (dh) => {
      const H = Math.max(h + 1, W) + dh;
      return ((H <= 3 * W && H + abL(U) <= V) ? ringO(n, W, ws, 0, H, V, s, t) : null);
    });
    if (r !== null) { return r; }
    return findSome([0, 1], (dh) => findSome([0, 1], (da) => {
      const H = Math.max(h - l + 2, W) + dh;
      const a1 = clampN(sub(l, half(sub(H, h - l + 1))), 8, sub(sub(V, 4), H));
      const a2 = ((l <= a1 && 9 <= l) ? sub(l, 1) : a1);
      const a = sub(a2, da);
      if (H <= 3 * W && Math.max(8, Math.floor(U / 6)) <= a && a <= l && h < a + H && a + H + abL(U) <= V) {
        return ringP(n, W, ws, a, H, V, s, t);
      }
      return null;
    }));
  });
}

function ltCan(n, U, V, s, t) {
  const O = boxO(U, V);
  const my = (q) => ffr(O, [false, true], false, q);
  const mx = (q) => ffr(O, [true, false], false, q);
  if (!(mem(O, s) && mem(O, t))) { return null; }
  const r = ltSplit(n, U, V, s, t);
  if (r !== null) { return r; }
  return findSome([false, true], (fl) => {
    const f1 = (fl ? my(s) : s);
    const f2 = (fl ? my(t) : t);
    const back = (P) => (fl ? P.map(my) : P);
    let b = null;
    if      (f1[0] < f2[0]) { b = bandCan(n, U, V, f1, f2); }
    else if (f2[0] < f1[0]) { b = omap(bandCan(n, U, V, f2, f1), rev); }
    b = omap(b, back);
    if (b !== null) { return b; }
    const g = findSome([false, true], (sd) =>
      (sd ? omap(ringCan(n, U, V, mx(f1), mx(f2)), (P) => P.map(mx)) : ringCan(n, U, V, f1, f2)));
    return omap(g, back);
  });
}

function ltGo(B, s, t) {
  const sw = lsw(B);
  const k = [false, false];
  if (!(mem(B, s) && mem(B, t))) { return null; }
  return omap(ltCan(B.w + B.h + 1, fU(B, sw), fV(B, sw), ffr(B, k, sw, s), ffr(B, k, sw, t)), (P) => P.map((q) => fto(B, k, sw, q)));
}

function longPath(B, s, t) {
  if (nearK(B, s) !== null) { return lsGo(B.w + B.h + 1, B, s, t); }
  if (nearK(B, t) !== null) { return omap(lsGo(B.w + B.h + 1, B, t, s), rev); }
  return ltGo(B, s, t);
}

// ---------------------------------------------------------------------------
// Narrow long boxes (Narrow.lean)

function spliceAt(c, c1, Q, L) {
  for (let i = 0; i + 1 < L.length; i++) {
    const x = L[i], y = L[i + 1];
    if (eq(x, c) && eq(y, c1))      { return L.slice(0, i).concat([c], Q, [c1], L.slice(i + 2)); }
    else if (eq(x, c1) && eq(y, c)) { return L.slice(0, i).concat([c1], rev(Q), [c], L.slice(i + 2)); }
  }
  return L;
}

function minExcH(U) {
  const m = Math.max(4, Math.floor((U + 2) / 3));
  return m + (m % 2);
}

const singleMax = (U) => Math.min(3 * U, Math.max(2 * minExcH(U), U + half(U)));

function excTileGo(fuel, U, H) {
  if (fuel === 0) { return []; }
  if (H <= singleMax(U)) {
    const P = onePath(boxO(U, H), [0, 0], [1, 0]);
    return (P === null ? [] : P);
  }
  const h0 = U + (U % 2);
  const h1 = (sub(H, h0) < minExcH(U) ? sub(half(H), half(H) % 2) : h0);
  const Pbot = onePath(boxO(U, h1), [0, 0], [1, 0]);
  const Pbot0 = (Pbot === null ? [] : Pbot);
  const Ptop = excTileGo(fuel - 1, U, sub(H, h1)).map((q) => fto(box(0, h1, U, sub(H, h1)), [true, false], false, q));
  return spliceAt([sub(U, 1), sub(h1, 1)], [sub(U, 2), sub(h1, 1)], Ptop, Pbot0);
}

const excTile = (U, H) => excTileGo(H, U, H);

const ny0 = (U, s) => (minExcH(U) + 4 <= s[1] ? sub(sub(s[1], 4), sub(s[1], 4) % 2) : 0);
const ny1 = (U, V, t) => (t[1] + 5 + minExcH(U) <= V ? t[1] + 5 + sub(V, t[1] + 5) % 2 : V);
const na = (U, s) => s[1] + 4 + sub(s[1] + 4, ny0(U, s)) % 2;
const nb = (U, s, t) => sub(sub(t[1], 3), sub(sub(t[1], 3), na(U, s)) % 2);
const nE = (U, s) => pickC([0, sub(na(U, s), 1)], [1, sub(na(U, s), 1)], 1 - col(s));
const nF = (U, s, t) => pickC([sub(U, 1), sub(nb(U, s, t), 1)], [sub(U, 2), sub(nb(U, s, t), 1)], 1 - col([nE(U, s)[0], na(U, s)]));

function nCore(U, V, s, t) {
  if (sub(t[1], s[1]) <= 12) { return stgPath(box(0, ny0(U, s), U, sub(ny1(U, V, t), ny0(U, s))), s, t); }
  const L = lcGo(U + V + 1, box(0, na(U, s), U, sub(nb(U, s, t), na(U, s))), [nE(U, s)[0], na(U, s)], nF(U, s, t));
  return stgPath(box(0, ny0(U, s), U, sub(na(U, s), ny0(U, s))), s, nE(U, s)).concat(
    (L === null ? [] : L),
    stgPath(box(0, nb(U, s, t), U, sub(ny1(U, V, t), nb(U, s, t))), [nF(U, s, t)[0], nb(U, s, t)], t));
}

const excHigh = (U, V, y1) => excTile(U, sub(V, y1)).map((q) => fto(box(0, y1, U, sub(V, y1)), [true, false], false, q));
const excLow = (U, y0) => excTile(U, y0).map((q) => fto(boxO(U, y0), [false, true], false, q));

function nCan(U, V, s, t) {
  const y1 = ny1(U, V, t), y0 = ny0(U, s);
  const P1 = (y1 < V ? spliceAt([sub(U, 1), sub(y1, 1)], [sub(U, 2), sub(y1, 1)], excHigh(U, V, y1), nCore(U, V, s, t)) : nCore(U, V, s, t));
  return (0 < y0 ? spliceAt([0, y0], [1, y0], excLow(U, y0), P1) : P1);
}

function narrowPath(B, s, t) {
  const sw = lsw(B);
  const k = [false, false];
  const s1 = ffr(B, k, sw, s), t1 = ffr(B, k, sw, t);
  const P = (s1[1] <= t1[1] ? nCan(fU(B, sw), fV(B, sw), s1, t1) : rev(nCan(fU(B, sw), fV(B, sw), t1, s1)));
  return P.map((q) => fto(B, k, sw, q));
}

// ---------------------------------------------------------------------------
// Every box (NarrowMain.lean, FullMain.lean)

function stgAny(B, s, t) {
  if (4 * B.w <= 9 * B.h && 4 * B.h <= 9 * B.w) { return stgPath(B, s, t); }
  if (20 <= Math.min(B.w, B.h)) {
    const P = longPath(B, s, t);
    return (P === null ? [] : P);
  }
  return narrowPath(B, s, t);
}

const stgFull = (B, s, t) => ((4 <= B.w && 4 <= B.h) ? stgAny(B, s, t) : ipsBox(B, s, t));

// The st-Gilbert path of the w x h grid from s to t: a list of cells, or []
// when the problem has no Hamiltonian path.
//
function stgilbert(w, h, s, t) {
  if (!(s[0] < w && s[1] < h && t[0] < w && t[1] < h) || eq(s, t)) { return []; }
  if (!ipsAcceptable(w, h, s, t)) { return []; }
  return stgFull(boxO(w, h), s, t);
}

return {
  stgilbert, stgFull, stgAny, stgPath, stgRules, longPath, narrowPath, ipsPath, ipsBox, ipsAcceptable,
  onePath, stPath, tCan, wGo, lcGo, coverB, box, boxO,
  initTables, isReady,
  // parts, for unit tests
  tRun, ringCan,
};
}));
