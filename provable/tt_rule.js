// SPDX-License-Identifier: CC0-1.0
//
// tt_rule.js
//
// Exact JS ports of the Lean W validity (from gen_wtab.js) and of the Lean T
// steps (TwoT.lean) with the success predicates of the proved parts (InvS for
// one-interior jobs, Inv1 for corner jobs, InvW plus admissible colourings
// for W jobs). Run: node tt_rule.js MINSIDE MAXSIDE (both-interior states,
// aspect <= 5/2).
//
"use strict";
function col(p) { return ((p[0] + p[1]) & 1); }
function same(p, q) { return ( (p[0] === q[0]) && (p[1] === q[1]) ); }
function adj(p, q) { return ( (Math.abs(p[0] - q[0]) + Math.abs(p[1] - q[1])) === 1 ); }
//// Ports of the Lean definitions (Two.lean)
//----------------------------------------------------------------------------

function shapeOK(w, h) { return ( (w >= 4) && (h >= 4) && (w <= 3 * h) && (h <= 3 * w) ); }
function even(w, h) { return ( ((w * h) % 2) === 0 ); }
function zLeaf(U, V) { var a = Math.max(U, V), b = Math.min(U, V); return ( (a <= 7) || ((b <= 7) && (a <= 8)) ); }
function cutsM(L) {
  var m = Math.floor(L / 2), out = [];
  for (var d = 0; d <= L; d++) {
    [Math.max(m - d, 0), m + d + 1].forEach(function (c) {
      if ( (4 <= c) && (c + 4 <= L) && (L <= 3 * c) && (3 * c <= 2 * L) ) { out.push(c); }
    });
  }
  return out;
}
function wB1(lp, V) { return ( lp ? [0, V - 2] : [1, V - 1] ); }
function trapAt(c, s, t) { return ( adj(s, c) && adj(t, c) ); }
function wTrap(U, V, s, t) {
  return ( trapAt([0, 0], s, t) || trapAt([U - 1, 0], s, t) || trapAt([0, V - 1], s, t) || trapAt([U - 1, V - 1], s, t) );
}
var S4 = [[1, 0], [0, 1], [2, 1], [1, 2]];
function wInf(lp, U, V, s, t) {
  var inS = function (p) { return S4.some(function (z) { return same(z, p); }); };
  return ( !lp && (U === 4) && (V === 4) && inS(s) && inS(t) );
}
function invW(lp, U, V, s, t) {
  if ( !shapeOK(U, V) || !even(U, V) ) { return false; }
  var inb = function (p) { return ( (p[0] >= 0) && (p[0] < U) && (p[1] >= 0) && (p[1] < V) ); };
  if ( !inb(s) || !inb(t) || same(s, t) ) { return false; }
  var cs = [[U - 1, 0], [U - 1, 1], [0, V - 1], wB1(lp, V)];
  if ( cs.some(function (z) { return ( same(z, s) || same(z, t) ); }) ) { return false; }
  return ( !wTrap(U, V, s, t) && !wInf(lp, U, V, s, t) );
}
function off(s, t, cells) { return !cells.some(function (z) { return ( same(z, s) || same(z, t) ); }); }
function wValid(lp, U, V, s, t, w) {
  var c = w.c;
  switch (w.k) {
  case "sepx": {
    if ( (s[0] < c) !== (c <= t[0]) ) { return false; }
    if ( !shapeOK(c, V) || !shapeOK(U - c, V) ) { return false; }
    var lo = ( (s[0] < c) ? s : t ), hi = ( (s[0] < c) ? t : s );
    return ( (even(c, V) || (col(lo) === 0)) && (even(U - c, V) || (col(hi) === (c % 2))) );
  }
  case "sepy": {
    if ( (s[1] < c) !== (c <= t[1]) ) { return false; }
    if ( !shapeOK(U, c) || !shapeOK(U, V - c) ) { return false; }
    var lo2 = ( (s[1] < c) ? s : t ), hi2 = ( (s[1] < c) ? t : s );
    return ( (even(U, c) || (col(lo2) === 0)) && (even(U, V - c) || (col(hi2) === (c % 2))) );
  }
  case "peelx": {
    if ( (c <= s[0]) !== (c <= t[0]) ) { return false; }
    if ( !shapeOK(c, V) || !shapeOK(U - c, V) || !even(c, V) || !even(U - c, V) ) { return false; }
    if (c <= s[0]) { return ( off(s, t, [[c, V - 1], [c, V - 2]]) && !trapAt([c, 0], s, t) ); }
    return ( off(s, t, [[c - 1, 0], [c - 1, 1]]) && !trapAt([c - 1, V - 1], s, t) && !wInf(lp, c, V, s, t) );
  }
  case "peely": {
    if ( (c <= s[1]) !== (c <= t[1]) ) { return false; }
    if ( !shapeOK(U, c) || !shapeOK(U, V - c) || !even(U, c) || !even(U, V - c) ) { return false; }
    if (c <= s[1]) {
      var rot = function (p) { return [U - 1 - p[0], V - 1 - p[1]]; };
      return ( off(s, t, [[U - 1, c], [U - 2, c]]) && !trapAt([0, c], s, t) &&
               ( !lp || !wInf(false, U, V - c, rot(s), rot(t)) ) );
    }
    return ( off(s, t, [[0, c - 1], [1, c - 1]]) && !trapAt([U - 1, c - 1], s, t) && !wInf(false, U, c, s, t) );
  }
  }
  return false;
}
function wCands(U, V) {
  var o = [];
  cutsM(U).forEach(function (c) { o.push({ k: "sepx", c: c }); });
  cutsM(V).forEach(function (c) { o.push({ k: "sepy", c: c }); });
  cutsM(U).forEach(function (c) { o.push({ k: "peelx", c: c }); });
  cutsM(V).forEach(function (c) { o.push({ k: "peely", c: c }); });
  return o;
}
function wPlan(lp, U, V, s, t) {
  var cs = wCands(U, V);
  for (var i = 0; i < cs.length; i++) { if (wValid(lp, U, V, s, t, cs[i])) { return cs[i]; } }
  return null;
}

//----------------------------------------------------------------------------

// ---- success predicates of the proved parts ----
function inB(B, p) { return ( (p[0] >= B.x0) && (p[0] < B.x0 + B.w) && (p[1] >= B.y0) && (p[1] < B.y0 + B.h) ); }
function compat(B, a, b) {
  if ( ((B.w % 2) === 1) && ((B.h % 2) === 1) ) { var m = (B.x0 + B.y0) % 2; return ( (col(a) === m) && (col(b) === m) ); }
  return ( col(a) !== col(b) );
}
function nearC(B, p) {
  if (!inB(B, p)) { return -1; }
  var cs = [[B.x0, B.y0], [B.x0 + B.w - 1, B.y0], [B.x0, B.y0 + B.h - 1], [B.x0 + B.w - 1, B.y0 + B.h - 1]];
  for (var k = 0; k < 4; k++) { if (Math.abs(cs[k][0] - p[0]) + Math.abs(cs[k][1] - p[1]) <= 1) { return k; } }
  return -1;
}
function shapeB(B) { return shapeOK(B.w, B.h); }
// InvS: one-interior job from port p (near a corner) to end e
function invS(B, p, e) { return ( shapeB(B) && inB(B, e) && !same(e, p) && compat(B, p, e) && (nearC(B, p) >= 0) ); }
// Inv1: corner job between a and b near different corners
function inv1(B, a, b) {
  if ( !shapeB(B) || !compat(B, a, b) ) { return false; }
  var cs = [[B.x0, B.y0], [B.x0 + B.w - 1, B.y0], [B.x0, B.y0 + B.h - 1], [B.x0 + B.w - 1, B.y0 + B.h - 1]];
  for (var ka = 0; ka < 4; ka++) for (var kb = 0; kb < 4; kb++) {
    if (ka === kb) continue;
    if ( inB(B, a) && inB(B, b) && (Math.abs(cs[ka][0] - a[0]) + Math.abs(cs[ka][1] - a[1]) <= 1) && (Math.abs(cs[kb][0] - b[0]) + Math.abs(cs[kb][1] - b[1]) <= 1) ) { return true; }
  }
  return false;
}
function pickC(a, b, k) { return ( (col(a) === k) ? a : b ); }
function evenBx(B) { return ( ((B.w * B.h) % 2) === 0 ); }
// admissible port colouring of a W job (s, t, pa, pb)
function adm(s, t, pa, pb) { return ( (col(s) === col(t)) ? ( (col(pa) === 1 - col(s)) && (col(pb) === 1 - col(s)) ) : (col(pa) !== col(pb)) ); }

// ---- T steps in the frame (box U x V at the origin) ----
function tSepOK(U, V, s, t, c, j) {
  var L = { x0: 0, y0: 0, w: c, h: V }, R = { x0: c, y0: 0, w: U - c, h: V };
  if ( (s[0] < c) && (c <= t[0]) ) { return ( invS(L, [c - 1, j], s) && invS(R, [c, j], t) ); }
  if ( (t[0] < c) && (c <= s[0]) ) { return ( invS(R, [c, j], s) && invS(L, [c - 1, j], t) ); }
  return false;
}
// zoom: success iff for the bit, corner jobs valid and the produced ports admissible, and the quadrant InvW
// (W is complete: some ports work; working ports are admissible; so if every admissible colouring is produced
// by a bit with valid corner jobs, the zoom succeeds). Returns the set of bits that are 'good'.
function tZoomPorts(U, V, c, r, sp, a) {
  var R1, R2, pa, pb, j1, g, h1, j2;
  if (!sp) {
    R1 = { x0: c, y0: 0, w: U - c, h: V }; R2 = { x0: 0, y0: r, w: c, h: V - r };
    pa = pickC([c - 1, 0], [c - 1, 1], a ? 0 : 1); j1 = [c, pa[1]];
    g = pickC([c, V - 1], [c, V - 2], evenBx(R1) ? 1 - col(j1) : col(j1)); h1 = [c - 1, g[1]];
    j2 = pickC([0, r], [1, r], evenBx(R2) ? 1 - col(h1) : col(h1)); pb = [j2[0], r - 1];
  } else {
    R1 = { x0: 0, y0: r, w: U, h: V - r }; R2 = { x0: c, y0: 0, w: U - c, h: r };
    pb = pickC([0, r - 1], [1, r - 1], a ? 0 : 1); j1 = [pb[0], r];
    g = pickC([U - 1, r], [U - 2, r], evenBx(R1) ? 1 - col(j1) : col(j1)); h1 = [g[0], r - 1];
    j2 = pickC([c, 0], [c, 1], evenBx(R2) ? 1 - col(h1) : col(h1)); pa = [c - 1, j2[1]];
  }
  return { ok: inv1(R1, j1, g) && inv1(R2, h1, j2), pa: pa, pb: pb };
}
function tZoomOK(U, V, s, t, c, r, sp) {
  if ( !((s[0] < c) && (s[1] < r) && (t[0] < c) && (t[1] < r)) ) { return false; }
  if (!invW(false, c, r, s, t)) { return false; }
  // every admissible colouring must come from a bit with valid corner jobs
  var cands = [];
  for (var a = 0; a < 2; a++) { var z = tZoomPorts(U, V, c, r, sp, a); if (z.ok) { cands.push(z); } }
  var need = [];
  [[0, 0], [0, 1], [1, 0], [1, 1]].forEach(function (bb) {
    var pa = ( bb[0] ? [c - 1, 1] : [c - 1, 0] ), pb = ( bb[1] ? [1, r - 1] : [0, r - 1] );
    if (adm(s, t, pa, pb)) { need.push([pa, pb]); }
  });
  return need.every(function (n) { return cands.some(function (z) { return ( same(z.pa, n[0]) && same(z.pb, n[1]) ); }); });
}
function tUturnOK(U, V, s, t, c, r, a) {
  if ( !((c <= s[0]) && (c <= t[0])) ) { return false; }
  var Rs = { x0: 0, y0: 0, w: c, h: V };
  var m0 = pickC([c, 0], [c, 1], a ? 0 : 1), k0 = [c - 1, m0[1]];
  var k1 = pickC([c - 1, V - 1], [c - 1, V - 2], evenBx(Rs) ? 1 - col(k0) : col(k0)), m1 = [c, k1[1]];
  var B0 = { x0: c, y0: 0, w: U - c, h: r }, B1 = { x0: c, y0: r, w: U - c, h: V - r };
  if (!inv1(Rs, k0, k1)) { return false; }
  if ( (s[1] < r) && (r <= t[1]) ) { return ( invS(B0, m0, s) && invS(B1, m1, t) ); }
  if ( (t[1] < r) && (r <= s[1]) ) { return ( invS(B1, m1, s) && invS(B0, m0, t) ); }
  return false;
}
// frames: (k, sw) as ffr of One.lean
function ffr(U, V, k, sw, p) {
  var x = ( k[0] ? (U - 1 - p[0]) : p[0] ), y = ( k[1] ? (V - 1 - p[1]) : p[1] );
  return ( sw ? [y, x] : [x, y] );
}
function tAny(U, V, s, t) {
  // exhaustive over the Lean candidates: which kinds succeed
  var res = {};
  [false, true].forEach(function (sw) {
    var U2 = sw ? V : U, V2 = sw ? U : V, s2 = ffr(U, V, [0, 0], sw, s), t2 = ffr(U, V, [0, 0], sw, t);
    cutsM(U2).forEach(function (c) { [0, 1, V2 - 1, V2 - 2].forEach(function (j) { if (tSepOK(U2, V2, s2, t2, c, j)) res.sep = 1; }); });
  });
  [[0, 0], [1, 0], [0, 1], [1, 1]].forEach(function (k) {
    var s2 = ffr(U, V, k, false, s), t2 = ffr(U, V, k, false, t);
    cutsM(U).forEach(function (c) { cutsM(V).forEach(function (r) { [false, true].forEach(function (sp) {
      if (tZoomOK(U, V, s2, t2, c, r, sp)) res.zoom = 1; }); }); });
  });
  [[0, 0], [1, 0], [0, 1], [1, 1]].forEach(function (k) { [false, true].forEach(function (sw) {
    var U2 = sw ? V : U, V2 = sw ? U : V, s2 = ffr(U, V, k, sw, s), t2 = ffr(U, V, k, sw, t);
    cutsM(U2).forEach(function (c) { cutsM(V2).forEach(function (r) { [0, 1].forEach(function (a) {
      if (tUturnOK(U2, V2, s2, t2, c, r, a)) res.uturn = 1; }); }); });
  }); });
  return res;
}
function nearAny(U, V, p) {
  var cs = [[0, 0], [U - 1, 0], [0, V - 1], [U - 1, V - 1]];
  return cs.some(function (c) { return ( Math.abs(c[0] - p[0]) + Math.abs(c[1] - p[1]) <= 1 ); });
}
module.exports = { tAny: tAny, tSepOK: tSepOK, tZoomOK: tZoomOK, tUturnOK: tUturnOK, ffr: ffr, cutsM: cutsM, nearAny: nearAny, invW: invW, compat: compat,
  col: col, same: same, shapeOK: shapeOK, inv1: inv1, invS: invS, pickC: pickC, evenBx: evenBx, adm: adm, wB1: wB1, inB: inB };
if (require.main === module) {
  var N0 = Number(process.argv[2] || 10), N = Number(process.argv[3] || 16), tot = 0, bad = 0, ex = [], kinds = {};
  for (var U = N0; U <= N; U++) for (var V = N0; V <= N; V++) {
    if ( (2 * U > 5 * V) || (2 * V > 5 * U) ) continue;
    var B = { x0: 0, y0: 0, w: U, h: V };
    for (var i = 0; i < U * V; i++) for (var j2 = i + 1; j2 < U * V; j2++) {
      var s = [i % U, Math.floor(i / U)], t = [j2 % U, Math.floor(j2 / U)];
      if ( nearAny(U, V, s) || nearAny(U, V, t) || !compat(B, s, t) ) continue;
      tot++;
      var r = tAny(U, V, s, t), k = Object.keys(r).sort().join("+");
      kinds[k] = (kinds[k] || 0) + 1;
      if (!k) { bad++; if (ex.length < 6) ex.push([U, V, s, t]); }
    }
  }
  console.log(N0 + ".." + N, "states", tot, "no step", bad, JSON.stringify(kinds), JSON.stringify(ex));
}
