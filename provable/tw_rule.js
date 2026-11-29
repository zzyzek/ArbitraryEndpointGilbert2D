// SPDX-License-Identifier: CC0-1.0
//
// tw_rule.js
//
// Both ends interior. Two more job types on top of sz_rule.js (S, Z, and the
// corner jobs C):
//
//   T  one path s -> t, both anywhere; sides >= 4, aspect <= 3, compatible.
//   W  two paths, even area, sides >= 4, aspect <= 3; port e1 on the side
//      u = U-1 at v in {0, 1}, port e2 on the side v = V-1 at u in {0, 1};
//      ends s, t anywhere else, off the four candidate port cells. Each end
//      is joined to one port (either pairing).
//
// Rules (cuts in the middle third, first valid candidate; geometry never
// depends on colours):
//
//   T sep   a cut with s, t on different sides: S on each side, joined at a
//           junction at either end of the cut line.
//   T zoom  s, t in the quadrant [0,c) x [0,r) of the frame of some corner:
//           C on [c,U) x [0,V), C on [0,c) x [r,V), W on the quadrant.
//   W sep   a cut with s, t on different sides: one port on each side (true
//           for every vertical and every horizontal cut): S on each side.
//   W peel  both ends on one side of a cut: C on the other side (between its
//           port and a junction), W on the ends' side (the junction is the
//           new port, at the corner that keeps the opposite-corner ports).
//
// usage: MODE=T|W node tw_rule.js MAXSIDE
//
"use strict";

var SZ = require("./sz_rule.js");
var col = SZ.col, same = SZ.same, inB = SZ.inB, shapeOK = SZ.shapeOK, even = SZ.even, compat = SZ.compat,
    frame = SZ.frame, cuts = SZ.cuts, nearMid = SZ.nearMid, invC = SZ.invC, LS = SZ.LS, LZ = SZ.LZ,
    twoFeasible = SZ.twoFeasible, st = SZ.st, fail = SZ.fail;

var N = Number(process.argv[2] || 12), MODE = process.env.MODE || "T", EXW = Number(process.env.EXW || 0);

function sJob(B, pi, x, tag) {
  // An S job child: pi next to a corner of B.
  if (SZ.invS(B, pi, x) !== null) { return fail(tag + " S invariant: " + SZ.invS(B, pi, x), { B: B, pi: pi, x: x }); }
  return SZ.S(B, pi, x);
}

//----------------------------------------------------------------------------
// T
//----------------------------------------------------------------------------

function invT(B, s, t) {
  if (!shapeOK(B)) { return "shape"; }
  if ( !inB(B, s) || !inB(B, t) || same(s, t) ) { return "cells"; }
  if (!compat(B, s, t)) { return "colour"; }
  return null;
}

// Separation in the frame F (origin corner 0, orientation sw): returns the
// children or null.
function tSep(B, s, t, F) {
  var U = F.U, V = F.V, sf = F.fr(s), tf = F.fr(t), cs = cuts(U);
  for (var i = 0; i < cs.length; i++) {
    var c = cs[i];
    if (!nearMid(c, U)) { continue; }
    var lo = null, hi = null;
    if ( (sf[0] < c) && (tf[0] >= c) ) { lo = s; hi = t; }
    else if ( (tf[0] < c) && (sf[0] >= c) ) { lo = t; hi = s; }
    else { continue; }
    var L = F.box(0, c, 0, V), R = F.box(c, U, 0, V);
    if ( !shapeOK(L) || !shapeOK(R) ) { continue; }
    var vs = [0, 1, V - 1, V - 2];
    for (var j = 0; j < 4; j++) {
      var uL = F.to(c - 1, vs[j]), vR = F.to(c, vs[j]);
      if ( same(uL, lo) || same(vR, hi) || !compat(L, uL, lo) || !compat(R, vR, hi) ) { continue; }
      return { L: L, R: R, uL: uL, vR: vR, lo: lo, hi: hi };
    }
  }
  return null;
}

// Zoom in the frame of corner k (both orientations): returns the plan.
function tZoomPlan(B, s, t) {
  for (var k = 0; k < 4; k++) {
    for (var sw = 0; sw < 2; sw++) {
      var F = frame(B, k, sw === 1), U = F.U, V = F.V, sf = F.fr(s), tf = F.fr(t), cs = cuts(U), rs = cuts(V);
      for (var i = 0; i < cs.length; i++) {
        for (var j = 0; j < rs.length; j++) {
          var c = cs[i], r = rs[j];
          if ( !nearMid(c, U) || !nearMid(r, V) ) { continue; }
          if ( (sf[0] >= c) || (tf[0] >= c) || (sf[1] >= r) || (tf[1] >= r) ) { continue; }
          var Q = F.box(0, c, 0, r), Ri = F.box(c, U, 0, V), TL = F.box(0, c, r, V);
          if ( !shapeOK(Q) || !shapeOK(Ri) || !shapeOK(TL) || !even(Q) ) { continue; }
          if ( even(B) && ( !even(Ri) || !even(TL) ) ) { continue; }
          var bad = [[c - 1, 0], [c - 1, 1], [0, r - 1], [1, r - 1]];
          if ( bad.some(function (p) { return ( (p[0] === sf[0]) && (p[1] === sf[1]) ) || ( (p[0] === tf[0]) && (p[1] === tf[1]) ); }) ) { continue; }
          return { F: F, c: c, r: r, Q: Q, Ri: Ri, TL: TL };
        }
      }
    }
  }
  return null;
}

var tmemo = new Map();
function T(B, s, t) {
  var e = invT(B, s, t);
  if (e !== null) { return fail("T invariant: " + e, { B: B, s: s, t: t }); }
  if (LS(B)) { st("T leaf"); return true; }
  var key = [B.w, B.h, (B.x0 + B.y0) & 1, s[0] - B.x0, s[1] - B.y0, t[0] - B.x0, t[1] - B.y0].join(",");
  if (tmemo.has(key)) { return tmemo.get(key); }
  tmemo.set(key, true);
  var r = Trun(B, s, t);
  tmemo.set(key, r);
  return r;
}

function Trun(B, s, t) {
  var sws = ( (B.h > B.w) ? [true, false] : [false, true] );
  for (var o = 0; o < 2; o++) {
    var sp = tSep(B, s, t, frame(B, 0, sws[o]));
    if (sp !== null) {
      st("T sep");
      return ( sJob(sp.L, sp.uL, sp.lo, "T sep") && sJob(sp.R, sp.vR, sp.hi, "T sep") );
    }
  }
  var P = tZoomPlan(B, s, t);
  if (P === null) { return fail("T no plan " + Math.max(B.w, B.h) + "x" + Math.min(B.w, B.h), { B: B, s: s, t: t }); }
  st("T zoom");
  var F = P.F, U = F.U, V = F.V, c = P.c, r = P.r, any = false;
  for (var a = 0; a < 2; a++) {
    var p1 = F.to(c, 0), p1b = F.to(c, 1), G1 = ( (col(p1) === a) ? p1 : p1b );
    var b2 = ( even(P.Ri) ? (1 - a) : a ), q1 = F.to(c, V - 1), q1b = F.to(c, V - 2), G2 = ( (col(q1) === b2) ? q1 : q1b );
    var H1 = F.to(F.fr(G2)[0] - 1, F.fr(G2)[1]);
    var b3 = ( even(P.TL) ? (1 - col(H1)) : col(H1) ), h1 = F.to(0, r), h1b = F.to(1, r), H2 = ( (col(h1) === b3) ? h1 : h1b );
    var E1 = F.to(c - 1, F.fr(G1)[1]), E2 = F.to(F.fr(H2)[0], r - 1);
    if ( (invC(P.Ri, G1, G2) !== null) || (invC(P.TL, H1, H2) !== null) ) { continue; }
    any = true;
    if (Wq(P.Q, s, t, E1, E2)) { st("T zoom bit " + a); return true; }
  }
  return fail(( any ? "T zoom no bit" : "T zoom no colour" ), { B: B, s: s, t: t, c: c, r: r });
}

//----------------------------------------------------------------------------
// W
//----------------------------------------------------------------------------

// Canonical frame: e1 on the side u = U-1 near v = 0, e2 on the side
// v = V-1 near u = 0, U >= V preferred. Corner of the frame: the corner
// between the two port sides... the frame origin is the corner opposite to
// neither port: (0,0) is the corner adjacent to e2's side start and e1's
// side start.
function wFrame(Q, e1, e2) {
  var best = null;
  for (var k = 0; k < 4; k++) {
    for (var sw = 0; sw < 2; sw++) {
      var F = frame(Q, k, sw === 1), a = F.fr(e1), b = F.fr(e2), z = null;
      if ( (a[0] === F.U - 1) && (a[1] <= 1) && (b[1] === F.V - 1) && (b[0] <= 1) ) { z = { F: F, E1: e1, E2: e2 }; }
      else if ( (b[0] === F.U - 1) && (b[1] <= 1) && (a[1] === F.V - 1) && (a[0] <= 1) ) { z = { F: F, E1: e2, E2: e1 }; }
      if ( (z !== null) && ( (best === null) || ((F.U >= F.V) && (best.F.U < best.F.V)) ) ) { best = z; }
    }
  }
  return best;
}

function invW(Q, s, t, e1, e2) {
  if ( !shapeOK(Q) || !even(Q) ) { return "shape"; }
  var cells = [s, t, e1, e2];
  if ( cells.some(function (p) { return !inB(Q, p); }) ) { return "outside"; }
  for (var i = 0; i < 4; i++) { for (var j = i + 1; j < 4; j++) { if (same(cells[i], cells[j])) { return "repeat"; } } }
  if (wFrame(Q, e1, e2) === null) { return "ports"; }
  return null;
}

// W plan in the canonical frame: separation, then peels toward the ends.
function wPlan(Q, s, t, Z0) {
  var F = Z0.F, U = F.U, V = F.V, sf = F.fr(s), tf = F.fr(t), cs = cuts(U), rs = cuts(V), i, c, r;
  var wide = ( (2 * U > 3 * V) || (V < 8) );
  for (i = 0; i < cs.length; i++) {
    c = cs[i];
    if (!nearMid(c, U)) { continue; }
    if ( ((sf[0] < c) === (tf[0] < c)) ) { continue; }
    if ( !shapeOK(F.box(0, c, 0, V)) || !shapeOK(F.box(c, U, 0, V)) ) { continue; }
    return { kind: "sepV", c: c };
  }
  if (!wide) {
    for (i = 0; i < rs.length; i++) {
      r = rs[i];
      if (!nearMid(r, V)) { continue; }
      if ( ((sf[1] < r) === (tf[1] < r)) ) { continue; }
      if ( !shapeOK(F.box(0, U, 0, r)) || !shapeOK(F.box(0, U, r, V)) ) { continue; }
      return { kind: "sepH", r: r };
    }
  }
  // Peels: both ends left of c (peel right), right of c (peel left), below r
  // (peel top), above r (peel bottom).
  var opts = [];
  for (i = 0; i < cs.length; i++) {
    c = cs[i];
    if (!nearMid(c, U)) { continue; }
    if ( !shapeOK(F.box(0, c, 0, V)) || !shapeOK(F.box(c, U, 0, V)) ) { continue; }
    if ( !even(F.box(0, c, 0, V)) || !even(F.box(c, U, 0, V)) ) { continue; }
    if ( (sf[0] < c) && (tf[0] < c) ) { opts.push({ kind: "peelR", c: c, blk: [[c - 1, 0], [c - 1, 1]] }); }
    if ( (sf[0] >= c) && (tf[0] >= c) ) { opts.push({ kind: "peelL", c: c, blk: [[c, V - 1], [c, V - 2]] }); }
  }
  if (!wide) {
    for (i = 0; i < rs.length; i++) {
      r = rs[i];
      if (!nearMid(r, V)) { continue; }
      if ( !shapeOK(F.box(0, U, 0, r)) || !shapeOK(F.box(0, U, r, V)) ) { continue; }
      if ( !even(F.box(0, U, 0, r)) || !even(F.box(0, U, r, V)) ) { continue; }
      if ( (sf[1] < r) && (tf[1] < r) ) { opts.push({ kind: "peelT", r: r, blk: [[0, r - 1], [1, r - 1]] }); }
      if ( (sf[1] >= r) && (tf[1] >= r) ) { opts.push({ kind: "peelB", r: r, blk: [[U - 1, r], [U - 2, r]] }); }
    }
  }
  for (i = 0; i < opts.length; i++) {
    var o = opts[i];
    if ( o.blk.some(function (p) { return ( (p[0] === sf[0]) && (p[1] === sf[1]) ) || ( (p[0] === tf[0]) && (p[1] === tf[1]) ); }) ) { continue; }
    return o;
  }
  return null;
}

// Children of a W plan for given ports (colour-dependent cells).
function wKids(Q, s, t, Z0, P) {
  var F = Z0.F, U = F.U, V = F.V, E1 = Z0.E1, E2 = Z0.E2, sf = F.fr(s), c = P.c, r = P.r, k = { C: [], S: [], W: null };
  function pk(list, cl) { for (var i = 0; i < list.length; i++) { var p = F.to(list[i][0], list[i][1]); if (col(p) === cl) { return p; } } return null; }
  if (P.kind === "sepV") {
    var sl = ( sf[0] < c ), L = F.box(0, c, 0, V), R = F.box(c, U, 0, V);
    k.S.push([L, E2, ( sl ? s : t )]);
    k.S.push([R, E1, ( sl ? t : s )]);
    return k;
  }
  if (P.kind === "sepH") {
    var sb = ( sf[1] < r ), Bo = F.box(0, U, 0, r), To = F.box(0, U, r, V);
    k.S.push([Bo, E1, ( sb ? s : t )]);
    k.S.push([To, E2, ( sb ? t : s )]);
    return k;
  }
  if (P.kind === "peelR") {
    var f1 = pk([[c - 1, 0], [c - 1, 1]], col(E1));
    k.C.push([F.box(c, U, 0, V), F.to(c, F.fr(f1)[1]), E1]);
    k.W = [F.box(0, c, 0, V), s, t, f1, E2];
    return k;
  }
  if (P.kind === "peelL") {
    var g = pk([[c, V - 1], [c, V - 2]], col(E2));
    k.C.push([F.box(0, c, 0, V), E2, F.to(c - 1, F.fr(g)[1])]);
    k.W = [F.box(c, U, 0, V), s, t, E1, g];
    return k;
  }
  if (P.kind === "peelT") {
    var f2 = pk([[0, r - 1], [1, r - 1]], col(E2));
    k.C.push([F.box(0, U, r, V), E2, F.to(F.fr(f2)[0], r)]);
    k.W = [F.box(0, U, 0, r), s, t, E1, f2];
    return k;
  }
  // peelB
  var h = pk([[U - 1, r], [U - 2, r]], col(E1));
  k.C.push([F.box(0, U, 0, r), E1, F.to(F.fr(h)[0], r - 1)]);
  k.W = [F.box(0, U, r, V), s, t, h, E2];
  return k;
}

var wmemo = new Map();
function Wq(Q, s, t, e1, e2) {
  // Quiet run: true if the W job succeeds (no failure recorded unless the
  // invariant breaks).
  return W(Q, s, t, e1, e2, true);
}
function W(Q, s, t, e1, e2, quiet) {
  var e = invW(Q, s, t, e1, e2);
  if (e !== null) { return fail("W invariant: " + e, { Q: Q, s: s, t: t, e1: e1, e2: e2 }); }
  if (LZ(Q)) {
    var ok = ( twoFeasible(Q, s, e1, e2, t) || twoFeasible(Q, s, e2, e1, t) );
    if (!ok && !quiet) { fail("W leaf infeasible " + Math.max(Q.w, Q.h) + "x" + Math.min(Q.w, Q.h), { Q: Q, s: s, t: t, e1: e1, e2: e2 }); }
    st(ok ? "W leaf" : "W leaf bad");
    return ok;
  }
  var key = [Q.w, Q.h, (Q.x0 + Q.y0) & 1].concat([s, t, e1, e2].map(function (p) { return (p[0] - Q.x0) + "_" + (p[1] - Q.y0); })).join(",") + (quiet ? "q" : "");
  if (wmemo.has(key)) { return wmemo.get(key); }
  wmemo.set(key, true);
  var Z0 = wFrame(Q, e1, e2), P = wPlan(Q, s, t, Z0), r;
  if (P === null) { r = ( quiet ? false : fail("W no plan " + Math.max(Q.w, Q.h) + "x" + Math.min(Q.w, Q.h), { Q: Q, s: s, t: t, e1: e1, e2: e2 }) ); wmemo.set(key, r); return r; }
  st("W " + P.kind);
  var K = wKids(Q, s, t, Z0, P), ok2 = true;
  K.C.forEach(function (cj) { if (invC(cj[0], cj[1], cj[2]) !== null) { ok2 = false; if (!quiet) { fail("W " + P.kind + " C: " + invC(cj[0], cj[1], cj[2]), { Q: Q, s: s, t: t, C: cj }); } } });
  K.S.forEach(function (sj) {
    if (!ok2) { return; }
    if (SZ.invS(sj[0], sj[1], sj[2]) !== null) { ok2 = false; if (!quiet) { fail("W " + P.kind + " S: " + SZ.invS(sj[0], sj[1], sj[2]), { Q: Q, s: s, t: t, S: sj }); } return; }
    ok2 = SZ.S(sj[0], sj[1], sj[2]);
  });
  if (ok2 && K.W) { ok2 = W(K.W[0], K.W[1], K.W[2], K.W[3], K.W[4], quiet); }
  wmemo.set(key, ok2);
  return ok2;
}

//----------------------------------------------------------------------------
// Enumeration
//----------------------------------------------------------------------------

var t0 = Date.now(), cnt = 0;
for (var w = 4; w <= N; w++) {
  for (var h = 4; h <= N; h++) {
    if ( (w > 3 * h) || (h > 3 * w) ) { continue; }
    for (var par = 0; par < 2; par++) {
      var B = { x0: par, y0: 0, w: w, h: h }, n = w * h, cells = [];
      for (var i = 0; i < n; i++) { cells.push([par + (i % w), Math.floor(i / w)]); }
      if (MODE === "T") {
        for (var i1 = 0; i1 < n; i1++) {
          for (var i2 = i1 + 1; i2 < n; i2++) {
            var s0 = cells[i1], t0c = cells[i2];
            if (invT(B, s0, t0c) !== null) { continue; }
            cnt++;
            T(B, s0, t0c);
          }
        }
      }
    }
  }
}
var fl = {};
SZ.fails.forEach(function (v, k) { fl[k] = v; });
console.log(JSON.stringify({ N: N, mode: MODE, count: cnt, stats: SZ.stats, fails: fl, secs: (Date.now() - t0) / 1000 }, null, 1));
