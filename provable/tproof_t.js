// SPDX-License-Identifier: CC0-1.0
//
// tproof_t.js
//
// The case split of the Lean T coverage proof (TwoTMain.lean), tested on
// every state that satisfies only the facts the proof has in each branch.
//
// Facts after "no sep" (regime facts, a' = ceil(V/3), b' = ceil(U/3)):
//   XR: hx <= lx + 3  or  lx + a' + 3 > U  or  hx < a' + 2  or  2a' + 1 > U
//   YR: the same in y with b'.
// Branches (U >= V; U < V is the mirror):
//   YB (y-close or y-banded: hy <= ly + 3 or ly + b' + 3 > V or hy < b' + 2):
//     zoom E0 in the corner frame by span, closed-form sizes.
//   not YB: U-turn in frame (kx, false), kx = 1 iff lx < U - 1 - hx,
//     closed-form c, r, a.
// Each step is checked with the exact Lean step (tt_rule.js) and with the
// tCuts bounds. States: both ends not within distance 1 of a corner, colour
// compatible, XR and YR (sep may or may not exist).
//
// usage: node tproof_t.js MIN MAX [ASP]   |   node tproof_t.js rand SEED COUNT MAXS
//
"use strict";
var T = require("./tt_rule.js");
function ev(n) { return n + (n % 2); }
function cd3(n) { return Math.floor((n + 2) / 3); }
function col(p) { return (p[0] + p[1]) % 2; }

// lean: regime facts
function XR(U, V, lx, hx) {
  var a = cd3(V);
  var c0 = Math.max(lx + 2, a);
  var one = ( (c0 <= hx - 1) && (c0 <= U - a) );
  var four = ( (hx <= lx + 3) || (lx + a + 3 > U) || (hx < a + 2) || (2 * a + 1 > U) );
  if (process.env.WEAK) { return four; }
  return ( four && ( !one || ( (c0 % 2 === 1) && (V % 2 === 1) && (U % 2 === 0) ) ) );
}
function band(U, V, lx, hx) {
  var a = cd3(V);
  return ( (hx <= lx + 3) || (lx + a + 3 > U) || (hx < a + 2) );
}

// lean: zoom sizes (A0: c even; B1: r even)
function zE0(U, V, X, Y) {
  var cf = Math.max(4, X + 2), rf = Math.max(4, Y + 2);
  var c = ev(Math.max(cf, Math.max(cd3(Math.max(0, V - rf)), cd3(rf))));
  return [c, Math.max(rf, cd3(c))];
}
function zE1(U, V, X, Y) {
  var cf = Math.max(4, X + 2), rf = Math.max(4, Y + 2);
  var r = ev(Math.max(rf, Math.max(cd3(Math.max(0, U - cf)), cd3(cf))));
  return [Math.max(cf, cd3(r)), r];
}
function zoomCheck(U, V, s, t) {
  var lx = Math.min(s[0], t[0]), hx = Math.max(s[0], t[0]), ly = Math.min(s[1], t[1]), hy = Math.max(s[1], t[1]);
  var k = [ ( (lx + hx > U - 1) ? 1 : 0 ), ( (ly + hy > V - 1) ? 1 : 0 ) ];
  var s2 = T.ffr(U, V, k, false, s), t2 = T.ffr(U, V, k, false, t);
  var X = Math.max(s2[0], t2[0]), Y = Math.max(s2[1], t2[1]);
  var sp = ( (U >= V) ? 0 : 1 );
  var cr = ( (sp === 0) ? zE0(U, V, X, Y) : zE1(U, V, X, Y) );
  var c = cr[0], r = cr[1];
  var sh = function (w, h) { return ( (w >= 4) && (h >= 4) && (w <= 3 * h) && (h <= 3 * w) ); };
  var zc = ( (c + 4 <= U) && (r + 4 <= V) && sh(c, r) &&
             ( (sp === 0) ? ( sh(U - c, V) && sh(c, V - r) ) : ( sh(U, V - r) && sh(U - c, r) ) ) );
  return { zc: zc, ok: ( zc && T.tZoomOK(U, V, s2, t2, c, r, sp === 1) ) };
}

// lean: U-turn in frame (k, false) of a box U2 x V2 (ends s2, t2 in the frame)
function uturnCanon(U2, V2, s2, t2, todd) {
  var lx2 = Math.min(s2[0], t2[0]), ly2 = Math.min(s2[1], t2[1]), hy2 = Math.max(s2[1], t2[1]);
  var want = ( todd ? 0 : (U2 % 2) );
  var wmin = Math.max(4, cd3(V2 - Math.floor(V2 / 2)));
  var c0 = Math.min(lx2, U2 - wmin);
  var c1 = ( (c0 % 2 === want) ? c0 : c0 - 1 );
  var onPort = function (p) { return ( (p[0] === c1) && ( (p[1] <= 1) || (p[1] + 2 >= V2) ) ); };
  var c = ( (onPort(s2) || onPort(t2)) ? c1 - 2 : c1 );
  if (process.env.ALLC) {
    var sh2 = function (w, h) { return ( (w >= 4) && (h >= 4) && (w <= 3 * h) && (h <= 3 * w) ); };
    var all = true;
    for (var d = 0; d <= 3; d++) {
      var cc = c0 - d, ww = U2 - cc;
      var rr0 = Math.max(ly2 + 1, Math.max(4, Math.max(cd3(ww), Math.max(0, V2 - 3 * ww))));
      for (var e = 0; e <= 1; e++) {
        var rr = rr0 + e;
        if ( !( (cc >= 4) && sh2(cc, V2) && (cc <= lx2) && (rr <= hy2) && sh2(ww, rr) && sh2(ww, V2 - rr) ) ) { all = false; }
      }
    }
    if (!all) { return { uc: false, ok: false }; }
  }
  var w = U2 - c;
  var r0 = Math.max(ly2 + 1, Math.max(4, Math.max(cd3(w), Math.max(0, V2 - 3 * w))));
  var r = ( todd ? ev(r0) : r0 );
  var e0 = ( (s2[1] < r) ? s2 : t2 );
  var a = ( todd ? 0 : ( (col(e0) === 1) ? 1 : 0 ) );
  var sh = function (w, h) { return ( (w >= 4) && (h >= 4) && (w <= 3 * h) && (h <= 3 * w) ); };
  var uc = ( (c >= 4) && sh(c, V2) && (c <= lx2) && (r <= hy2) && sh(w, r) && sh(w, V2 - r) && (r + 4 <= V2) );
  return { uc: uc, ok: ( uc && T.tUturnOK(U2, V2, s2, t2, c, r, a) ) };
}
function uturnCheck(U, V, s, t, todd) {
  var lx = Math.min(s[0], t[0]), hx = Math.max(s[0], t[0]), ly = Math.min(s[1], t[1]), hy = Math.max(s[1], t[1]);
  if (U >= V) {
    var k = [ ( (lx < U - 1 - hx) ? 1 : 0 ), 0 ];
    return uturnCanon(U, V, T.ffr(U, V, k, false, s), T.ffr(U, V, k, false, t), todd);
  }
  var k2 = [0, ( (ly < V - 1 - hy) ? 1 : 0 )];
  return uturnCanon(V, U, T.ffr(U, V, k2, true, s), T.ffr(U, V, k2, true, t), todd);
}

// any sep of the rules (every cut with parts >= 4, every junction row), in the box's own frame
function anySep(U, V, s, t) {
  for (var c = 4; c + 4 <= U; c++) {
    var js = [0, 1, V - 1, V - 2];
    for (var q = 0; q < 4; q++) { if (T.tSepOK(U, V, s, t, c, js[q])) { return [c, js[q]]; } }
  }
  return null;
}
// the extended seps: odd parts with the colour condition (strict), or non-strict for ends 1 or 2 apart
function extSep(U, V, s, t) {
  var lo = ( (s[0] <= t[0]) ? s : t ), hi = ( (s[0] <= t[0]) ? t : s );
  var d = hi[0] - lo[0];
  var cs = [];
  if (d === 1 || d === 2) cs.push(lo[0] + 1);
  if (d >= 3) cs.push(Math.max(lo[0] + 2, Math.floor((V + 2) / 3)));
  for (var i = 0; i < cs.length; i++) {
    var c = cs[i], js = [0, 1, V - 1, V - 2];
    for (var q = 0; q < 4; q++) { if (T.tSepOK(U, V, s, t, c, js[q])) { return [c, js[q]]; } }
  }
  return null;
}
function check(U, V, s, t) {
  var lx = Math.min(s[0], t[0]), hx = Math.max(s[0], t[0]), ly = Math.min(s[1], t[1]), hy = Math.max(s[1], t[1]);
  if ( !(XR(U, V, lx, hx) && XR(V, U, ly, hy)) ) { return null; }
  if (process.env.EXT) {
    var sT = [s[1], s[0]], tT = [t[1], t[0]];
    if (extSep(U, V, s, t) || extSep(V, U, sT, tT)) { return "ES"; }
  }
  if (process.env.ANYSEP) {
    var sT2 = [s[1], s[0]], tT2 = [t[1], t[0]];
    if (anySep(U, V, s, t) || anySep(V, U, sT2, tT2)) { return "AS"; }
  }
  var todd = ( ((U * V) % 2) === 1 );
  var z = zoomCheck(U, V, s, t), u = uturnCheck(U, V, s, t, todd);
  if (z.zc && !z.ok) { return "ZC NOT VALID"; }
  if (u.uc && !u.ok) { return "UC NOT VALID"; }
  return ( (z.zc ? "Z" : "-") + (u.uc ? "U" : "-") );
}

function report(tot, st, ex, label) { console.log(label, "states", tot, JSON.stringify(st), JSON.stringify(ex)); }
function ok(U, V, s, t) {
  return ( (s[0] !== t[0] || s[1] !== t[1]) && !T.nearAny(U, V, s) && !T.nearAny(U, V, t) &&
           T.compat({ x0: 0, y0: 0, w: U, h: V }, s, t) );
}
if (process.argv[2] === "rand") {
  var seed = Number(process.argv[3] || 1), CNT = Number(process.argv[4] || 100000), MAXS = Number(process.argv[5] || 100);
  var MINS = Number(process.env.MINS || 20);
  var st32 = (seed * 2654435761) >>> 0 || 1;
  var rnd = function () { st32 ^= st32 << 13; st32 >>>= 0; st32 ^= st32 >>> 17; st32 ^= st32 << 5; st32 >>>= 0; return st32 / 4294967296; };
  var tot = 0, st = {}, ex = [];
  while (tot < CNT) {
    var U = MINS + Math.floor(rnd() * (MAXS - MINS + 1)), V = MINS + Math.floor(rnd() * (MAXS - MINS + 1));
    if ( process.env.A3 ? ( (U > 3 * V) || (V > 3 * U) ) : ( process.env.A52 ? ( (2 * U > 5 * V) || (2 * V > 5 * U) ) : ( (4 * U > 9 * V) || (4 * V > 9 * U) ) ) ) continue;
    var s = [Math.floor(rnd() * U), Math.floor(rnd() * V)], t, m = rnd();
    if (m < 0.5) { t = [s[0] + Math.floor(rnd() * 9) - 4, s[1] + Math.floor(rnd() * 9) - 4]; }
    else if (m < 0.75) { t = [s[0] + Math.floor(rnd() * 3) - 1, Math.floor(rnd() * V)]; }
    else if (m < 0.9) { t = [Math.floor(rnd() * U), s[1] + Math.floor(rnd() * 3) - 1]; }
    else { t = [Math.floor(rnd() * U), Math.floor(rnd() * V)]; }
    if ( (t[0] < 0) || (t[1] < 0) || (t[0] >= U) || (t[1] >= V) || !ok(U, V, s, t) ) continue;
    var k = check(U, V, s, t);
    if (k === null) continue;
    tot++;
    st[k] = (st[k] || 0) + 1;
    if ( (/VALID|--/.test(k)) && ex.length < Number(process.env.NEX || 8) ) ex.push([k, U, V, s, t]);
  }
  report(tot, st, ex, "random to " + MAXS);
} else {
  var N0 = Number(process.argv[2] || 20), N = Number(process.argv[3] || 24), ASP = Number(process.argv[4] || 2.25);
  var tot2 = 0, st2 = {}, ex2 = [];
  for (var U2 = N0; U2 <= N; U2++) for (var V2 = N0; V2 <= N; V2++) {
    if ( (U2 > ASP * V2) || (V2 > ASP * U2) ) continue;
    for (var i = 0; i < U2 * V2; i++) for (var j2 = i + 1; j2 < U2 * V2; j2++) {
      var s2 = [i % U2, Math.floor(i / U2)], t2 = [j2 % U2, Math.floor(j2 / U2)];
      if (!ok(U2, V2, s2, t2)) continue;
      var k2 = check(U2, V2, s2, t2);
      if (k2 === null) continue;
      tot2++;
      st2[k2] = (st2[k2] || 0) + 1;
      if ( (/VALID|--/.test(k2)) && ex2.length < 8 ) ex2.push([k2, U2, V2, s2, t2]);
    }
  }
  report(tot2, st2, ex2, N0 + ".." + N + " aspect " + ASP);
}
