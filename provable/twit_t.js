// SPDX-License-Identifier: CC0-1.0
//
// twit_t.js
//
// Explicit witness for the T job (both ends interior, both sides >= 10,
// aspect <= 5/2), each step checked with the exact ports of the Lean steps
// (tt_rule.js): a sep at the first separating cut with valid parts, parity
// (odd box, or even parts) and a free junction of the right colour (x, then
// y); else a fitted zoom at the corner of the ends' bounding box (options A,
// A2, B, INF); else a U-turn on the first feasible side.
//
// usage: node twit_t.js MINSIDE MAXSIDE [ASPECT] | node twit_t.js rand SEED COUNT MAXSIDE
//
"use strict";
var T = require("./tt_rule.js");
function shape(w, h) { return ( (w >= 4) && (h >= 4) && (w <= 3 * h) && (h <= 3 * w) ); }
function spreadX(U, V, s, t, todd) {
  // a separating cut with valid parts and a free junction of the right colour
  var lx = Math.min(s[0], t[0]), hx = Math.max(s[0], t[0]);
  for (var c = lx + ( process.env.STRICT ? 2 : 1 ); c <= hx - ( process.env.STRICT ? 1 : 0 ); c++) {
    if ( !(shape(c, V) && shape(U - c, V)) ) continue;
    var lo = ( s[0] < c ) ? s : t, hi = ( s[0] < c ) ? t : s;
    var rows;
    if (todd) { rows = [0, V - 1]; }
    else if ((c * V) % 2 === 0) {
      rows = [ ( ((c - 1) % 2 === (hi[0] + hi[1]) % 2) ? 0 : 1 ), ( ((c - 1 + V - 1) % 2 === (hi[0] + hi[1]) % 2) ? V - 1 : V - 2 ) ];
    }
    else if ( ((lo[0] + lo[1]) % 2 === 0) && ((hi[0] + hi[1]) % 2 === 1) ) { rows = [0, V - 1]; }
    else { continue; }
    for (var q = 0; q < 2; q++) {
      var j = rows[q];
      if ( !( (lo[0] === c - 1 && lo[1] === j) || (hi[0] === c && hi[1] === j) ) ) { return [c, j]; }
    }
  }
  return null;
}
function ev(n) { return ( (n % 2 === 0) ? n : n + 1 ); }
function zoomTry(U, V, s2, t2, c, r, sp) {
  if ( (c + 4 > U) || (r + 4 > V) ) { return null; }
  if ( (c === 4) && (r === 4) && (s2[0] + s2[1] === 3) && (t2[0] + t2[1] === 3) ) { return null; }
  if (T.tZoomOK(U, V, s2, t2, c, r, sp === 1)) { return { ok: true, sp: sp }; }
  return null;
}
function cdiv3(n) { return Math.floor((n + 2) / 3); }
// Zoom sizes for split sp from the fitted lower bounds: raise r (sp 1) or c (sp 0) for the outer
// parts' aspect, then the other for the quadrant's aspect; parity: c even (A) or r even (B).
function zoomSize(U, V, cf, rf, sp, par) {
  // closed forms (no iteration)
  var evn = function (n) { return ( (n % 2 === 0) ? n : n + 1 ); };
  var c, r;
  if ( (par === "A") && (sp === 0) ) { c = evn(Math.max(cf, cdiv3(V - rf), cdiv3(rf))); r = Math.max(rf, cdiv3(c)); }
  else if ( (par === "A") && (sp === 1) ) { var c0 = evn(cf); r = Math.max(rf, cdiv3(U - c0), cdiv3(c0)); c = evn(Math.max(c0, cdiv3(r))); }
  else if ( (par === "B") && (sp === 0) ) { var r0 = evn(rf); c = Math.max(cf, cdiv3(V - r0), cdiv3(r0)); r = evn(Math.max(r0, cdiv3(c))); }
  else if (par === "B") { r = evn(Math.max(rf, cdiv3(U - cf), cdiv3(cf))); c = Math.max(cf, cdiv3(r)); }
  else if ( (par === "E") && (sp === 0) ) { var rE = evn(rf); c = evn(Math.max(cf, cdiv3(V - rE), cdiv3(rE))); r = evn(Math.max(rE, cdiv3(c))); }
  else { var cE = evn(cf); r = evn(Math.max(rf, cdiv3(U - cE), cdiv3(cE))); c = evn(Math.max(cE, cdiv3(r))); }
  return [c, r];
}
function zoomEven(U, V, s, t) {
  var kx = ( Math.max(s[0], t[0]) <= U - 1 - Math.min(s[0], t[0]) ) ? 0 : 1;
  var ky = ( Math.max(s[1], t[1]) <= V - 1 - Math.min(s[1], t[1]) ) ? 0 : 1;
  var k = [kx, ky], s2 = T.ffr(U, V, k, false, s), t2 = T.ffr(U, V, k, false, t);
  var hx = Math.max(s2[0], t2[0]), hy = Math.max(s2[1], t2[1]);
  var opts = ( process.env.EONLY ? [["E", 0], ["E", 1]] : [["A", 0], ["A", 1], ["B", 0], ["B", 1]] );
  if (process.env.MINIMAL) { opts = [["E", ( (U >= V) ? 0 : 1 )]]; }
  var fits = ( process.env.MINF ? [[2, 2], [1, 2], [2, 1], [1, 1]] : ( (process.env.F0 || process.env.MINIMAL) ? [[2, 2]] : [[2, 2], [1, 2], [2, 1], [1, 1]] ) );
  for (var f = 0; f < fits.length; f++) {
    var cf = Math.max(4, hx + fits[f][0]), rf = Math.max(4, hy + fits[f][1]);
    for (var o = 0; o < opts.length; o++) {
      var cr = zoomSize(U, V, cf, rf, opts[o][1], opts[o][0]);
      var z = zoomTry(U, V, s2, t2, cr[0], cr[1], opts[o][1]);
      if (z) { z.opt = opts[o][0] + opts[o][1] + "f" + f; return z; }
    }
  }
  if (process.env.MINIMAL) { return { ok: false, why: "none" }; }
  // the infeasible 4 x 4 jobs: a 6 x 4 or 4 x 6 quadrant
  var zi = zoomTry(U, V, s2, t2, 6, 4, 0) || zoomTry(U, V, s2, t2, 6, 4, 1) || zoomTry(U, V, s2, t2, 4, 6, 0) || zoomTry(U, V, s2, t2, 4, 6, 1);
  if (zi) { zi.opt = "INF"; return zi; }
  return { ok: false, why: "none" };
}
function col(p) { return (p[0] + p[1]) % 2; }
var SIDES = [[[0, 0], 0], [[1, 0], 0], [[0, 0], 1], [[0, 1], 1]];
function uturnSide(U, V, s, t, todd, side) {
  var k = SIDES[side][0], sw = SIDES[side][1];
  var U2 = sw ? V : U, V2 = sw ? U : V, s2 = T.ffr(U, V, k, sw === 1, s), t2 = T.ffr(U, V, k, sw === 1, t);
  var lx2 = Math.min(s2[0], t2[0]), ly2 = Math.min(s2[1], t2[1]), hy2 = Math.max(s2[1], t2[1]);
  var want = ( todd ? 0 : (U2 % 2) );
  var wmin = Math.max(4, Math.floor((V2 - Math.floor(V2 / 2) + 2) / 3));
  var c = Math.min(lx2, U2 - wmin);
  if (c % 2 !== want) { c -= 1; }
  var onPort = function (p) { return ( (p[0] === c) && ( (p[1] <= 1) || (p[1] >= V2 - 2) ) ); };
  if ( onPort(s2) || onPort(t2) ) { c -= 2; }
  if ( (c < 4) || (V2 > 3 * c) ) { return null; }
  var w = U2 - c;
  // r in (ly2, hy2], parity (T odd: even), both sub-parts w x r and w x (V2 - r) with aspect <= 3
  for (var r = ly2 + 1; r <= hy2; r++) {
    if ( todd && (r % 2 === 1) ) continue;
    if ( (r < 4) || (V2 - r < 4) || (w > 3 * r) || (r > 3 * w) || (w > 3 * (V2 - r)) || (V2 - r > 3 * w) ) continue;
    var e0 = ( (s2[1] < r) ? s2 : t2 );
    var a = ( todd ? 0 : ( (col(e0) === 1) ? 1 : 0 ) );
    return { ok: T.tUturnOK(U2, V2, s2, t2, c, r, a), c: c, r: r };
  }
  return null;
}

function sepCheck(U, V, s, t, cj) { return T.tSepOK(U, V, s, t, cj[0], cj[1]); }
function witness(U, V, s, t) {
  var todd = ( ((U * V) % 2) === 1 );
  var cx = spreadX(U, V, s, t, todd);
  if (cx) { return sepCheck(U, V, s, t, cx) ? "sepx" : "SEPX BAD"; }
  var sT = [s[1], s[0]], tT = [t[1], t[0]], cy = spreadX(V, U, sT, tT, todd);
  if (cy) { return sepCheck(V, U, sT, tT, cy) ? "sepy" : "SEPY BAD"; }
  var z = zoomEven(U, V, s, t);
  if (z.ok) { return "zoom " + z.opt; }
  for (var sd = 0; sd < 4; sd++) {
    var u = uturnSide(U, V, s, t, todd, sd);
    if (u) { return ( u.ok ? "uturn" : "UTURN BAD" ); }
  }
  return "NONE";
}
function report(tot, st, ex, label) { console.log(label, "states", tot, JSON.stringify(st), JSON.stringify(ex)); }
module.exports = { spreadX: spreadX, zoomEven: zoomEven, uturnSide: uturnSide, witness: witness, zoomSize: zoomSize };
if (require.main !== module) {
} else if (process.argv[2] === "rand") {
  var seed = Number(process.argv[3] || 1), CNT = Number(process.argv[4] || 100000), MAXS = Number(process.argv[5] || 100);
  var st32 = (seed * 2654435761) >>> 0 || 1;
  var rnd = function () { st32 ^= st32 << 13; st32 >>>= 0; st32 ^= st32 >>> 17; st32 ^= st32 << 5; st32 >>>= 0; return st32 / 4294967296; };
  var tot = 0, st = {}, ex = [];
  while (tot < CNT) {
    var MINS = Number(process.env.MINS || 10);
    var U = MINS + Math.floor(rnd() * (MAXS - MINS + 1)), V = MINS + Math.floor(rnd() * (MAXS - MINS + 1));
    var ASPR = Number(process.env.ASPR || 2.5);
    if ( (U > ASPR * V) || (V > ASPR * U) ) continue;
    var s = [Math.floor(rnd() * U), Math.floor(rnd() * V)], t;
    var m = rnd();
    if (m < 0.6) { t = [s[0] + Math.floor(rnd() * 9) - 4, s[1] + Math.floor(rnd() * 9) - 4]; }
    else if (m < 0.8) { t = [s[0] + Math.floor(rnd() * 3) - 1, Math.floor(rnd() * V)]; }
    else { t = [Math.floor(rnd() * U), Math.floor(rnd() * V)]; }
    if ( (t[0] < 0) || (t[1] < 0) || (t[0] >= U) || (t[1] >= V) || ((s[0] === t[0]) && (s[1] === t[1])) ) continue;
    if ( T.nearAny(U, V, s) || T.nearAny(U, V, t) || !T.compat({ x0: 0, y0: 0, w: U, h: V }, s, t) ) continue;
    tot++;
    var k = witness(U, V, s, t);
    st[k] = (st[k] || 0) + 1;
    if ( (/BAD|NONE/.test(k)) && ex.length < 6 ) ex.push([k, U, V, s, t]);
  }
  report(tot, st, ex, "random to " + MAXS);
} else {
  var N0 = Number(process.argv[2] || 10), N = Number(process.argv[3] || 14), ASP = Number(process.argv[4] || 2.5), ASPMIN = Number(process.argv[5] || 0);
  var tot2 = 0, st2 = {}, ex2 = [];
  for (var U2 = N0; U2 <= N; U2++) for (var V2 = N0; V2 <= N; V2++) {
    if ( (U2 > ASP * V2) || (V2 > ASP * U2) ) continue;
    if ( Math.max(U2, V2) < ASPMIN * Math.min(U2, V2) ) continue;
    var B = { x0: 0, y0: 0, w: U2, h: V2 };
    for (var i = 0; i < U2 * V2; i++) for (var j2 = i + 1; j2 < U2 * V2; j2++) {
      var s2 = [i % U2, Math.floor(i / U2)], t2 = [j2 % U2, Math.floor(j2 / U2)];
      if ( T.nearAny(U2, V2, s2) || T.nearAny(U2, V2, t2) || !T.compat(B, s2, t2) ) continue;
      tot2++;
      var k2 = witness(U2, V2, s2, t2);
      st2[k2] = (st2[k2] || 0) + 1;
      if ( (/BAD|NONE/.test(k2)) && ex2.length < 6 ) ex2.push([k2, U2, V2, s2, t2]);
    }
  }
  report(tot2, st2, ex2, N0 + ".." + N + " aspect " + ASPMIN + ".." + ASP);
}
