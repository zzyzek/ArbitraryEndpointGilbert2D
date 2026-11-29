// SPDX-License-Identifier: CC0-1.0
//
// sz_rule.js
//
// Rules for one interior end, with two job types besides the corner jobs,
// and a closure test over every state that satisfies the job invariants.
//
// Jobs (frame: origin at pi's corner; u, v axes):
//
//   C  corner job (Inv1 of the corner construction, solved by stPath).
//   S  one path, pi within distance 1 of a corner, x anywhere, sides >= 4,
//      aspect <= 3, colour compatible.
//   Z  two paths, even area, sides >= 4, aspect <= 3; pi within distance 1
//      of the origin corner; port e1 on the side u = U-1 at v in {0, 1};
//      port e2 on the side v = V-1 at u in {0, 1}; x anywhere else. Paths:
//      pi -> e1 and e2 -> x (type H) or pi -> e2 and e1 -> x (type V).
//
// Rules. Cuts lie in the middle third of the side (one fallback below);
// the first geometrically valid candidate is taken. Validity depends on the
// box, on x and on the colour of pi, never on the colour bit.
//
//   S sep     a cut between pi and x (either axis): C(pi side) + S(x side);
//             junction at either end of the cut line.
//   S zoom    x in the lower-left part [0,c) x [0,r): C on [c,U) x [0,V)
//             (left side, bottom end to top end), C on [0,c) x [r,V) (top-
//             right end to bottom-left end), Z on [0,c) x [0,r).
//   S lsplit  x in the top-left part [0,c) x [r,V): C on [0,c) x [0,r)
//             (pi to its bottom-right corner), C on [c,U) x [0,V), S on
//             [0,c) x [r,V) entered at its top-right corner.
//   S uturn   thin boxes: C on [c,U) x [0,V), two-path leaf on [0,c) x [0,V)
//             with both ports on its right side.
//   S sep     fallback with the cut in the middle half (up to side 36 used
//             only on 20 x 7 boxes).
//   Z H / V   a cut separating x from pi: C(pi + one port) + S(other port, x).
//   Z zoom    as S zoom, the ports e1, e2 move to the new quadrant; vpeel /
//             hpeel (one strip only) when x blocks the other new port; wide
//             boxes (2U > 3V or V < 8) peel on the right only.
//
// Colours. A Z job's terminal type (H, V, or leaf) comes from following the
// rules (look-ahead). Geometry is colour-independent, so the type is the
// same for both colour bits at the S zoom; the bit is chosen to fit it.
//
// usage: MODE=S|Z node sz_rule.js MAXSIDE
//
"use strict";

var zzn = require("./vendor/zzn.js");

var N    = Number(process.argv[2] || 16),
    MODE = process.env.MODE || "S";

function col(p) { return ((p[0] + p[1]) & 1); }
function same(p, q) { return ( (p[0] === q[0]) && (p[1] === q[1]) ); }
function inB(B, p) { return ( (p[0] >= B.x0) && (p[0] < B.x0 + B.w) && (p[1] >= B.y0) && (p[1] < B.y0 + B.h) ); }
function shapeOK(B) { return ( (B.w >= 4) && (B.h >= 4) && (B.w <= 3 * B.h) && (B.h <= 3 * B.w) ); }
function even(B) { return (((B.w * B.h) % 2) === 0); }
function compat(B, a, b) {
  if (even(B)) { return (col(a) !== col(b)); }
  var m = ((B.x0 + B.y0) & 1);
  return ( (col(a) === m) && (col(b) === m) );
}
function cornerOf(B, p) {
  var rx = p[0] - B.x0, ry = p[1] - B.y0;
  for (var k = 0; k < 4; k++) {
    var dx = ( (k & 1) ? (B.w - 1 - rx) : rx ), dy = ( (k & 2) ? (B.h - 1 - ry) : ry );
    if ( (dx + dy) <= 1 ) { return k; }
  }
  return -1;
}
function invC(B, a, b) {
  if (!shapeOK(B)) { return "shape"; }
  if ( !inB(B, a) || !inB(B, b) ) { return "outside"; }
  var ka = cornerOf(B, a), kb = cornerOf(B, b);
  if ( (ka < 0) || (kb < 0) ) { return "not near corner"; }
  if (ka === kb) { return "same corner"; }
  if (!compat(B, a, b)) { return "colour"; }
  return null;
}

function frame(B, k, sw) {
  var U = ( sw ? B.h : B.w ), V = ( sw ? B.w : B.h );
  return {
    U: U, V: V,
    to: function (u, v) {
      var x = ( sw ? v : u ), y = ( sw ? u : v );
      if (k & 1) { x = B.w - 1 - x; }
      if (k & 2) { y = B.h - 1 - y; }
      return [B.x0 + x, B.y0 + y];
    },
    fr: function (p) {
      var x = p[0] - B.x0, y = p[1] - B.y0;
      if (k & 1) { x = B.w - 1 - x; }
      if (k & 2) { y = B.h - 1 - y; }
      return ( sw ? [y, x] : [x, y] );
    },
    box: function (u0, u1, v0, v1) {
      var a = this.to(u0, v0), b = this.to(u1 - 1, v1 - 1);
      return { x0: Math.min(a[0], b[0]), y0: Math.min(a[1], b[1]), w: Math.abs(b[0] - a[0]) + 1, h: Math.abs(b[1] - a[1]) + 1 };
    }
  };
}

var fails = new Map(), stats = {};
function st(k) { stats[k] = (stats[k] || 0) + 1; }
function fail(kind, info) {
  if (!fails.has(kind)) { fails.set(kind, { n: 0, ex: JSON.stringify(info) }); }
  fails.get(kind).n++;
  return false;
}

var ZMAX = Number(process.env.ZMAX || 8);
function LS(B) { var a = Math.max(B.w, B.h), b = Math.min(B.w, B.h); return ( (a <= 7) || ((a <= 9) && (b <= 7)) ); }
function LZ(B) { var a = Math.max(B.w, B.h), b = Math.min(B.w, B.h); return ( (a <= 7) || ((b <= 7) && (a <= ZMAX)) || (process.env.Z88 && (a <= 8)) ); }

function rc(B, p) { return [p[1] - B.y0, p[0] - B.x0]; }
var dmemo = new Map();
function twoFeasible(B, a1, b1, a2, b2) {
  var k = [B.w, B.h, (B.x0 + B.y0) & 1].concat(rc(B, a1), rc(B, b1), rc(B, a2), rc(B, b2)).join(",");
  if (dmemo.has(k)) { return dmemo.get(k); }
  var cells = [a1, b1, a2, b2], ok = true;
  for (var i = 0; i < 4; i++) { for (var j = i + 1; j < 4; j++) { if (same(cells[i], cells[j])) { ok = false; } } }
  ok = ok && zzn.decide(zzn.Instance(B.h, B.w, rc(B, a1), rc(B, b1), rc(B, a2), rc(B, b2)));
  dmemo.set(k, ok);
  return ok;
}

// Cut positions in [4, L-4], nearest the middle first.
//
function cuts(L) {
  var m = Math.floor(L / 2), out = [];
  for (var d = 0; d <= L; d++) {
    [m - d, m + d + 1].forEach(function (c) {
      if ( (c >= 4) && (c <= L - 4) && (out.indexOf(c) < 0) ) { out.push(c); }
    });
  }
  return out;
}
function nearMid(c, L) { return ( (3 * c >= L) && (3 * c <= 2 * L) ); }

// Neighbour across a cut: cell p (frame coords) moved by (du, dv).
//
function nb(F, p, du, dv) { var f = F.fr(p); return F.to(f[0] + du, f[1] + dv); }

// First cell (u, v) of the list with colour cl.
//
function pick(F, list, cl) {
  for (var i = 0; i < list.length; i++) { var p = F.to(list[i][0], list[i][1]); if (col(p) === cl) { return p; } }
  return null;
}

//----------------------------------------------------------------------------
// S
//----------------------------------------------------------------------------

function invS(B, pi, x) {
  if (!shapeOK(B)) { return "shape"; }
  if ( !inB(B, pi) || !inB(B, x) || same(pi, x) ) { return "cells"; }
  if (cornerOf(B, pi) < 0) { return "pi not near corner"; }
  if (!compat(B, pi, x)) { return "colour"; }
  return null;
}

// Geometric plan for an S job: {kind, F, c, r} or null.
//
function sPlan(B, pi, x) {
  var k = cornerOf(B, pi), sws = ( (B.h > B.w) ? [true, false] : [false, true] ), i, o, F, U, V, xf, cs, rs;

  // Separation, either axis, near-middle cuts first.
  //
  for (o = 0; o < 2; o++) {
    F = frame(B, k, sws[o]); U = F.U; V = F.V; xf = F.fr(x); cs = cuts(U);
    for (i = 0; i < cs.length; i++) {
      var c = cs[i];
      if ( (xf[0] < c) || !nearMid(c, U) ) { continue; }
      if ( !shapeOK(F.box(0, c, 0, V)) || !shapeOK(F.box(c, U, 0, V)) ) { continue; }
      if (sepJ(B, pi, x, F, c) === null) { continue; }
      return { kind: "sep", F: F, c: c };
    }
  }

  // Zoom.
  //
  for (o = 0; o < 2; o++) {
    F = frame(B, k, sws[o]); U = F.U; V = F.V; xf = F.fr(x); cs = cuts(U); rs = cuts(V);
    for (i = 0; i < cs.length; i++) {
      for (var j = 0; j < rs.length; j++) {
        var c2 = cs[i], r2 = rs[j];
        if ( !nearMid(c2, U) || !nearMid(r2, V) ) { continue; }
        if ( (xf[0] >= c2) || (xf[1] >= r2) ) { continue; }
        var Q = F.box(0, c2, 0, r2), Ri = F.box(c2, U, 0, V), TL = F.box(0, c2, r2, V);
        if ( !shapeOK(Q) || !shapeOK(Ri) || !shapeOK(TL) || !even(Q) ) { continue; }
        if ( even(B) && ( !even(Ri) || !even(TL) ) ) { continue; }
        if ( ( (xf[0] === c2 - 1) && (xf[1] <= 1) ) || ( (xf[1] === r2 - 1) && (xf[0] <= 1) ) ) { continue; }
        return { kind: "zoom", F: F, c: c2, r: r2 };
      }
    }
  }

  // L-split: x in the top-left part [0,c) x [r,V). C on [0,c) x [0,r) (pi
  // to its bottom-right corner), C on [c,U) x [0,V) (left side, bottom to
  // top), S on [0,c) x [r,V) entered at its top-right corner.
  //
  for (o = 0; o < 2; o++) {
    F = frame(B, k, sws[o]); U = F.U; V = F.V; xf = F.fr(x); cs = cuts(U); rs = cuts(V);
    for (i = 0; i < cs.length; i++) {
      for (var j2 = 0; j2 < rs.length; j2++) {
        var c4 = cs[i], r4 = rs[j2];
        if ( !nearMid(c4, U) || !nearMid(r4, V) || (xf[0] >= c4) || (xf[1] < r4) ) { continue; }
        if ( !shapeOK(F.box(0, c4, 0, r4)) || !shapeOK(F.box(c4, U, 0, V)) || !shapeOK(F.box(0, c4, r4, V)) ) { continue; }
        if (lsplitJ(B, pi, x, F, c4, r4) === null) { continue; }
        return { kind: "lsplit", F: F, c: c4, r: r4 };
      }
    }
  }

  // U-turn onto a two-path leaf (boxes too thin for a zoom).
  //
  for (o = 0; o < 2; o++) {
    F = frame(B, k, sws[o]); U = F.U; V = F.V; xf = F.fr(x); cs = cuts(U);
    for (i = 0; i < cs.length; i++) {
      var c3 = cs[i], L3 = F.box(0, c3, 0, V), R3 = F.box(c3, U, 0, V);
      if ( (xf[0] >= c3) || !LZ(L3) || !shapeOK(L3) || !shapeOK(R3) || !even(L3) ) { continue; }
      if ( even(B) && !even(R3) ) { continue; }
      if ( (xf[0] === c3 - 1) && ( (xf[1] <= 1) || (xf[1] >= V - 2) ) ) { continue; }
      return { kind: "uturn", F: F, c: c3 };
    }
  }

  // Last resort: separation at a cut in the middle half.
  //
  for (o = 0; o < 2; o++) {
    F = frame(B, k, sws[o]); U = F.U; V = F.V; xf = F.fr(x); cs = cuts(U);
    for (i = 0; i < cs.length; i++) {
      var c5 = cs[i];
      if ( (xf[0] < c5) || (4 * c5 < U) || (4 * c5 > 3 * U) ) { continue; }
      if ( !shapeOK(F.box(0, c5, 0, V)) || !shapeOK(F.box(c5, U, 0, V)) ) { continue; }
      if (sepJ(B, pi, x, F, c5) === null) { continue; }
      return { kind: "sep", F: F, c: c5, far: true };
    }
  }
  return null;
}

// Junction of a separation at cut c: [uL, vR] with C(L, pi, uL) and
// S(R, vR, x) colour compatible, or null.
//
function sepJ(B, pi, x, F, c) {
  var V = F.V, L = F.box(0, c, 0, V), R = F.box(c, F.U, 0, V), vs = [0, 1, V - 1, V - 2];
  for (var i = 0; i < 4; i++) {
    var uL = F.to(c - 1, vs[i]), vR = F.to(c, vs[i]);
    if ( same(vR, x) || !compat(L, pi, uL) || !compat(R, vR, x) ) { continue; }
    return [uL, vR];
  }
  return null;
}

// Junctions of an L-split: [e1, g1, g2, h1] or null.
//
function lsplitJ(B, pi, x, F, c, r) {
  var U = F.U, V = F.V, Q = F.box(0, c, 0, r), Ri = F.box(c, U, 0, V), TL = F.box(0, c, r, V);
  for (var a = 0; a < 2; a++) {
    for (var b = 0; b < 2; b++) {
      var e1 = F.to(c - 1, a), g1 = F.to(c, a), g2 = F.to(c, V - 1 - b), h1 = F.to(c - 1, V - 1 - b);
      if ( same(h1, x) || !compat(Q, pi, e1) || !compat(Ri, g1, g2) || !compat(TL, h1, x) || same(e1, pi) ) { continue; }
      return [e1, g1, g2, h1];
    }
  }
  return null;
}

var smemo = new Map();
function S(B, pi, x) {
  var e = invS(B, pi, x);
  if (e !== null) { return fail("S invariant: " + e, { B: B, pi: pi, x: x }); }
  if (LS(B)) { st("S leaf"); return true; }
  var key = ["S", B.w, B.h, (B.x0 + B.y0) & 1, pi[0] - B.x0, pi[1] - B.y0, x[0] - B.x0, x[1] - B.y0].join(",");
  if (smemo.has(key)) { return smemo.get(key); }
  smemo.set(key, true);
  var r = Srun(B, pi, x);
  smemo.set(key, r);
  return r;
}

function Srun(B, pi, x) {
  var p = sPlan(B, pi, x);
  if (p === null) { var ff = frame(B, cornerOf(B, pi), (B.h > B.w)); return fail("S no plan " + Math.max(B.w, B.h) + "x" + Math.min(B.w, B.h), { B: B, pi: pi, x: x, xf: ff.fr(x) }); }
  var F = p.F, U = F.U, V = F.V, c = p.c, rr;
  if (p.kind === "sep") {
    st("S sep");
    var L = F.box(0, c, 0, V), R = F.box(c, U, 0, V);
    var J = sepJ(B, pi, x, F, c), uL = J[0], vR = J[1];
    if ( (L.w * L.h) % 2 ) { st("S sep odd"); }
    if (p.far) { st("S sep far"); st("far " + Math.max(B.w, B.h) + "x" + Math.min(B.w, B.h) + " c" + c + " xf" + F.fr(x).join("_")); }
    rr = invC(L, pi, uL);
    if (rr !== null) { return fail("S sep C: " + rr, { B: B, pi: pi, x: x, c: c }); }
    return S(R, vR, x);
  }
  if (p.kind === "lsplit") {
    st("S lsplit");
    var J4 = lsplitJ(B, pi, x, F, c, p.r), Q4 = F.box(0, c, 0, p.r), R4 = F.box(c, U, 0, V), T4 = F.box(0, c, p.r, V);
    var e4 = invC(Q4, pi, J4[0]) || invC(R4, J4[1], J4[2]);
    if (e4) { return fail("S lsplit C: " + e4, { B: B, pi: pi, x: x, c: c, r: p.r }); }
    return S(T4, J4[3], x);
  }
  if (p.kind === "uturn") {
    st("S uturn");
    var L3 = F.box(0, c, 0, V), R3 = F.box(c, U, 0, V), any = false;
    for (var a3 = 0; a3 < 2; a3++) {
      var q1 = pick(F, [[c, 0], [c, 1]], a3), q2 = pick(F, [[c, V - 1], [c, V - 2]], ( even(R3) ? (1 - a3) : a3 ));
      if (invC(R3, q1, q2) !== null) { continue; }
      var w1 = nb(F, q1, -1, 0), w2 = nb(F, q2, -1, 0);
      any = true;
      if ( twoFeasible(L3, pi, w1, w2, x) || twoFeasible(L3, pi, w2, w1, x) ) { st("S uturn ok"); return true; }
    }
    return fail(( any ? "S uturn leaf infeasible" : "S uturn no colour" ), { B: B, pi: pi, x: x, c: c });
  }
  st("S zoom");
  var r = p.r, Q = F.box(0, c, 0, r), Ri = F.box(c, U, 0, V), TL = F.box(0, c, r, V);
  var opts = [];
  for (var a = 0; a < 2; a++) {
    // a: colour of the right part's first end (c, k1).
    //
    var g1 = pick(F, [[c, 0], [c, 1]], a);
    var b2 = ( even(Ri) ? (1 - a) : a ), g2 = pick(F, [[c, V - 1], [c, V - 2]], b2);
    var h1 = nb(F, g2, -1, 0);
    var h2 = pick(F, [[0, r], [1, r]], ( even(TL) ? (1 - col(h1)) : col(h1) ));
    var e1 = nb(F, g1, -1, 0), e2 = nb(F, h2, 0, -1);
    if ( (invC(Ri, g1, g2) !== null) || (invC(TL, h1, h2) !== null) ) { continue; }
    opts.push({ e1: e1, e2: e2, la: laZ(Q, pi, x, e1, e2) });
  }
  if (opts.length === 0) { return fail("S zoom no colour", { B: B, pi: pi, x: x, c: c, r: r }); }
  if (opts.some(function (o) { return (o.la === null); })) { return fail("S zoom look-ahead null", { B: B, pi: pi, x: x, c: c, r: r }); }
  if ( (opts.length === 2) && (opts[0].la.type !== opts[1].la.type) ) { fail("S zoom bit changes type", { B: B, pi: pi, x: x }); }
  if ( (opts.length === 1) && even(B) ) { fail("S zoom even box, one bit", { B: B, pi: pi, x: x }); }
  for (var i = 0; i < opts.length; i++) {
    if (colourFits(opts[i].la, pi, x, opts[i].e1, opts[i].e2)) { return Z(Q, pi, x, opts[i].e1, opts[i].e2); }
  }
  return fail("S zoom no bit fits", { B: B, pi: pi, x: x, c: c, r: r, la: opts.map(function (o) { return o.la; }) });
}

function colourFits(la, pi, x, p1, p2) {
  if (la === null) { return false; }
  if (la.type === "leaf") { return la.ok; }
  if (la.type === "H") { return ( (col(p1) !== col(pi)) && (col(p2) !== col(x)) ); }
  return ( (col(p2) !== col(pi)) && (col(p1) !== col(x)) );
}

//----------------------------------------------------------------------------
// Z
//----------------------------------------------------------------------------

function zFrame(Q, pi, e1, e2) {
  var k = cornerOf(Q, pi), best = null;
  for (var sw = 0; sw < 2; sw++) {
    var F = frame(Q, k, sw === 1), a = F.fr(e1), b = F.fr(e2), z = null;
    if ( (a[0] === F.U - 1) && (a[1] <= 1) && (b[1] === F.V - 1) && (b[0] <= 1) ) { z = { F: F, E1: e1, E2: e2, sw: false }; }
    if ( (b[0] === F.U - 1) && (b[1] <= 1) && (a[1] === F.V - 1) && (a[0] <= 1) ) { z = { F: F, E1: e2, E2: e1, sw: true }; }
    if ( (z !== null) && ( (best === null) || (F.U >= F.V) ) ) { best = z; }
  }
  return best;
}

function invZ(Q, pi, x, e1, e2) {
  if ( !shapeOK(Q) || !even(Q) ) { return "shape"; }
  if ( [pi, x, e1, e2].some(function (p) { return !inB(Q, p); }) ) { return "outside"; }
  var cells = [pi, x, e1, e2];
  for (var i = 0; i < 4; i++) { for (var j = i + 1; j < 4; j++) { if (same(cells[i], cells[j])) { return "repeat"; } } }
  if (cornerOf(Q, pi) < 0) { return "pi"; }
  if (zFrame(Q, pi, e1, e2) === null) { return "ports"; }
  if ( (col(pi) !== col(x)) ? (col(e1) === col(e2)) : ((col(e1) !== 1 - col(pi)) || (col(e2) !== 1 - col(pi))) ) { return "port colours"; }
  return null;
}

// Geometric plan of a Z job (colour-free): {kind, Z0, c, r}.
//
function zPlan(Q, pi, x, e1, e2) {
  var Z0 = zFrame(Q, pi, e1, e2), F = Z0.F, U = F.U, V = F.V, xf = F.fr(x), cs = cuts(U), rs = cuts(V), i, j, c, r;
  var wide = ( (2 * U > 3 * V) || (V < 8) );
  if (!wide) {
    for (i = 0; i < rs.length; i++) {
      r = rs[i];
      if ( !nearMid(r, V) || (xf[1] < r) || (((U * r) % 2) !== 0) ) { continue; }
      if ( !shapeOK(F.box(0, U, 0, r)) || !shapeOK(F.box(0, U, r, V)) ) { continue; }
      return { kind: "H", Z0: Z0, r: r };
    }
  }
  for (i = 0; i < cs.length; i++) {
    c = cs[i];
    if ( !nearMid(c, U) || (xf[0] < c) || (((c * V) % 2) !== 0) ) { continue; }
    if ( !shapeOK(F.box(0, c, 0, V)) || !shapeOK(F.box(c, U, 0, V)) ) { continue; }
    return { kind: "V", Z0: Z0, c: c };
  }
  if (!wide) {
    for (i = 0; i < cs.length; i++) {
      for (j = 0; j < rs.length; j++) {
        c = cs[i]; r = rs[j];
        if ( !nearMid(c, U) || !nearMid(r, V) || (xf[0] >= c) || (xf[1] >= r) ) { continue; }
        var Q2 = F.box(0, c, 0, r), Ri = F.box(c, U, 0, V), TL = F.box(0, c, r, V);
        if ( !shapeOK(Q2) || !shapeOK(Ri) || !shapeOK(TL) || !even(Q2) || !even(Ri) || !even(TL) ) { continue; }
        if ( ( (xf[0] === c - 1) && (xf[1] <= 1) ) || ( (xf[1] === r - 1) && (xf[0] <= 1) ) ) { continue; }
        return { kind: "zoom", Z0: Z0, c: c, r: r };
      }
    }
  }
  // Peels: right part only (vpeel), or top part only (hpeel, not wide).
  //
  for (i = 0; i < cs.length; i++) {
    c = cs[i];
    if ( !nearMid(c, U) || (xf[0] >= c) ) { continue; }
    var Q3 = F.box(0, c, 0, V), R3 = F.box(c, U, 0, V);
    if ( !shapeOK(Q3) || !shapeOK(R3) || !even(Q3) || !even(R3) ) { continue; }
    if ( (xf[0] === c - 1) && (xf[1] <= 1) ) { continue; }
    return { kind: "vpeel", Z0: Z0, c: c };
  }
  if (!wide) {
    for (j = 0; j < rs.length; j++) {
      r = rs[j];
      if ( !nearMid(r, V) || (xf[1] >= r) ) { continue; }
      var Q4 = F.box(0, U, 0, r), T4 = F.box(0, U, r, V);
      if ( !shapeOK(Q4) || !shapeOK(T4) || !even(Q4) || !even(T4) ) { continue; }
      if ( (xf[1] === r - 1) && (xf[0] <= 1) ) { continue; }
      return { kind: "hpeel", Z0: Z0, r: r };
    }
  }
  return null;
}

// Junctions of a plan for given port cells (colour-dependent cells, fixed
// geometry). Returns the children.
//
function zKids(Q, pi, x, P) {
  var Z0 = P.Z0, F = Z0.F, U = F.U, V = F.V, E1 = Z0.E1, E2 = Z0.E2, c = P.c, r = P.r, f1, f2, kids = { C: [], S: null, Z: null };
  if (P.kind === "H") {
    kids.C.push([F.box(0, U, 0, r), pi, E1]);
    kids.S = [F.box(0, U, r, V), E2, x];
    return kids;
  }
  if (P.kind === "V") {
    kids.C.push([F.box(0, c, 0, V), pi, E2]);
    kids.S = [F.box(c, U, 0, V), E1, x];
    return kids;
  }
  var ne1 = E1, ne2 = E2;
  if ( (P.kind === "zoom") || (P.kind === "vpeel") ) {
    f1 = pick(F, [[c - 1, 0], [c - 1, 1]], col(E1));
    kids.C.push([F.box(c, U, 0, V), nb(F, f1, 1, 0), E1]);
    ne1 = f1;
  }
  if ( (P.kind === "zoom") || (P.kind === "hpeel") ) {
    var rr = r, uu = ( (P.kind === "zoom") ? c : U );
    f2 = pick(F, [[0, rr - 1], [1, rr - 1]], col(E2));
    kids.C.push([F.box(0, uu, rr, V), E2, nb(F, f2, 0, 1)]);
    ne2 = f2;
  }
  var Qn = ( (P.kind === "zoom") ? F.box(0, c, 0, r) : ( (P.kind === "vpeel") ? F.box(0, c, 0, V) : F.box(0, U, 0, r) ) );
  // Child ports in the parent's argument lineage order.
  //
  kids.Z = ( Z0.sw ? [Qn, pi, x, ne2, ne1] : [Qn, pi, x, ne1, ne2] );
  return kids;
}

function laZ(Q, pi, x, e1, e2) {
  if (LZ(Q)) { return { type: "leaf", ok: ( twoFeasible(Q, pi, e1, e2, x) || twoFeasible(Q, pi, e2, e1, x) ) }; }
  var P = zPlan(Q, pi, x, e1, e2);
  if (P === null) { return null; }
  if ( (P.kind === "H") || (P.kind === "V") ) {
    var t = P.kind;
    if (P.Z0.sw) { t = ( (t === "H") ? "V" : "H" ); }
    return { type: t };
  }
  var K = zKids(Q, pi, x, P);
  return laZ(K.Z[0], pi, x, K.Z[3], K.Z[4]);
}

var zmemo = new Map();
function Z(Q, pi, x, e1, e2) {
  var e = invZ(Q, pi, x, e1, e2);
  if (e !== null) { return fail("Z invariant: " + e, { Q: Q, pi: pi, x: x, e1: e1, e2: e2 }); }
  var la = laZ(Q, pi, x, e1, e2);
  if (la === null) { return fail("Z no plan", { Q: Q, pi: pi, x: x, e1: e1, e2: e2 }); }
  if (!colourFits(la, pi, x, e1, e2)) { return fail("Z colour/look-ahead", { Q: Q, pi: pi, x: x, e1: e1, e2: e2, la: la }); }
  if (LZ(Q)) { st("Z leaf"); return true; }
  var key = ["Z", Q.w, Q.h, (Q.x0 + Q.y0) & 1].concat([pi, x, e1, e2].map(function (p) { return (p[0] - Q.x0) + "_" + (p[1] - Q.y0); })).join(",");
  if (zmemo.has(key)) { return zmemo.get(key); }
  zmemo.set(key, true);
  var P = zPlan(Q, pi, x, e1, e2), K = zKids(Q, pi, x, P), ok = true;
  st("Z " + P.kind);
  K.C.forEach(function (cj) {
    var r = invC(cj[0], cj[1], cj[2]);
    if (r !== null) { ok = fail("Z " + P.kind + " C: " + r, { Q: Q, pi: pi, x: x, e1: e1, e2: e2, C: cj }); }
  });
  if (ok && K.S) { ok = S(K.S[0], K.S[1], K.S[2]); }
  if (ok && K.Z) { ok = Z(K.Z[0], K.Z[1], K.Z[2], K.Z[3], K.Z[4]); }
  zmemo.set(key, ok);
  return ok;
}

module.exports = { col: col, same: same, inB: inB, shapeOK: shapeOK, even: even, compat: compat,
                   cornerOf: cornerOf, invC: invC, frame: frame, cuts: cuts, nearMid: nearMid, nb: nb,
                   pick: pick, invS: invS, S: S, Z: Z, invZ: invZ, laZ: laZ, colourFits: colourFits,
                   LS: LS, LZ: LZ, twoFeasible: twoFeasible, fails: fails, stats: stats, st: st, fail: fail };

//----------------------------------------------------------------------------
// Enumeration over all invariant states.
//----------------------------------------------------------------------------
if (require.main === module) {

var t0 = Date.now(), counts = { S: 0, Z: 0 };
for (var w = 4; w <= N; w++) {
  for (var h = 4; h <= N; h++) {
    if ( (w > 3 * h) || (h > 3 * w) ) { continue; }
    for (var par = 0; par < 2; par++) {
      var B = { x0: par, y0: 0, w: w, h: h }, n = w * h, cells = [];
      for (var i = 0; i < n; i++) { cells.push([par + (i % w), Math.floor(i / w)]); }
      if (MODE === "S") {
        cells.forEach(function (pi) {
          if (cornerOf(B, pi) < 0) { return; }
          cells.forEach(function (x) {
            if (invS(B, pi, x) !== null) { return; }
            counts.S++; S(B, pi, x);
          });
        });
      } else {
        if (!even(B)) { continue; }
        for (var k = 0; k < 4; k++) {
          for (var sw = 0; sw < 2; sw++) {
            var F = frame(B, k, sw === 1), U = F.U, V = F.V;
            var pis = [F.to(0, 0), F.to(1, 0), F.to(0, 1)];
            for (var a1 = 0; a1 < 2; a1++) { for (var a2 = 0; a2 < 2; a2++) {
              var e1 = F.to(U - 1, a1), e2 = F.to(a2, V - 1);
              pis.forEach(function (pi) { cells.forEach(function (x) {
                if (invZ(B, pi, x, e1, e2) !== null) { return; }
                var la = laZ(B, pi, x, e1, e2);
                counts.Z++;
                if (la === null) { var zf = zFrame(B, pi, e1, e2); fail("Z no plan U" + zf.F.U + " V" + zf.F.V, { Q: B, pi: pi, x: x, xf: zf.F.fr(x), e1: e1, e2: e2 }); return; }
                if (!colourFits(la, pi, x, e1, e2)) { counts.Z--; return; }
                Z(B, pi, x, e1, e2);
              }); });
            } }
          }
        }
      }
    }
  }
}
var fl = {};
fails.forEach(function (v, k) { fl[k] = v; });
console.log(JSON.stringify({ N: N, mode: MODE, counts: counts, stats: stats, fails: fl, secs: (Date.now() - t0) / 1000 }, null, 1));
}
