// SPDX-License-Identifier: CC0-1.0
//
// tw3_rule.js
//
// Both ends interior with two-path jobs in three port layouts (canonical
// frame, U along the first axis):
//
//   O  p on the side u = U-1 at v <= 1, q on the side v = V-1 at u <= 1;
//   P  p on the side u = U-1 at v <= 1, q on the side u = 0 at v >= V-2;
//   S  p on the side v = 0 at u <= 1, q on the side v = 0 at u >= U-2.
//
// A layout is recognised in any of the 8 frames of the box. Ports sit at
// offset 0 or 1 from their corner along their side (by colour); the ends s,
// t avoid both candidate cells of each port.
//
// Rules (cuts in the middle third; geometry independent of port colours):
//
//   sep    a cut with one end and one port on each side: S on each side.
//   O      zoomBL, zoomTR, zoomPBR (toward p), peelR, peelL (-> P), and the
//          same in the transposed frame.
//   P      peelR, peelL (-> P), peelT, peelB (-> O).
//   S      peelR, peelL (-> O), lift (two C below the ends, S above).
//   T      sep (two S), zoom (-> O), uturn (-> S).
//
// usage: MODE=T|O|P|S node tw3_rule.js MAXSIDE
//
"use strict";

var SZ = require("./sz_rule.js");
var col = SZ.col, same = SZ.same, inB = SZ.inB, shapeOK = SZ.shapeOK, even = SZ.even, compat = SZ.compat,
    frame = SZ.frame, cuts = SZ.cuts, nearMid = SZ.nearMid, invC = SZ.invC, LS = SZ.LS, LZ = SZ.LZ,
    twoFeasible = SZ.twoFeasible, st = SZ.st, fail = SZ.fail;

var N = Number(process.argv[2] || 10), MODE = process.env.MODE || "T";
var ONLY = ( process.env.SHAPES ? process.env.SHAPES.split(";").map(function (z) { return z.split("x").map(Number); }) : null );

function mids(L) { return cuts(L).filter(function (c) { return nearMid(c, L); }); }
function eqf(a, b) { return ( (a[0] === b[0]) && (a[1] === b[1]) ); }

// Candidate cells (frame coordinates) of the two ports of a layout.
function layCands(L, U, V) {
  if (L === "O") { return [[[U - 1, 0], [U - 1, 1]], [[0, V - 1], [1, V - 1]]]; }
  if (L === "P") { return [[[U - 1, 0], [U - 1, 1]], [[0, V - 1], [0, V - 2]]]; }
  return [[[0, 0], [1, 0]], [[U - 1, 0], [U - 2, 0]]];
}

// Recognise the layout of (p, q) on Q: returns {L, F, P, Qp} with P, Qp the
// ports in layout order (P the first port, Qp the second), or null.
function recog(Q, p, q) {
  var best = null;
  for (var k = 0; k < 4; k++) {
    for (var sw = 0; sw < 2; sw++) {
      var F = frame(Q, k, sw === 1), a = F.fr(p), b = F.fr(q);
      ["O", "P", "S"].forEach(function (L) {
        var cs = layCands(L, F.U, F.V);
        var m1 = ( cs[0].some(function (z) { return eqf(z, a); }) && cs[1].some(function (z) { return eqf(z, b); }) );
        var m2 = ( cs[0].some(function (z) { return eqf(z, b); }) && cs[1].some(function (z) { return eqf(z, a); }) );
        if ( (m1 || m2) && (best === null) ) { best = { L: L, F: F, P: ( m1 ? p : q ), Qp: ( m1 ? q : p ) }; }
      });
    }
  }
  return best;
}

// A corner cell of Q whose two neighbours in Q are s and t (no two-path
// cover joins s and t to different ports through it).
function trapped(Q, s, t) {
  var cs = [[Q.x0, Q.y0], [Q.x0 + Q.w - 1, Q.y0], [Q.x0, Q.y0 + Q.h - 1], [Q.x0 + Q.w - 1, Q.y0 + Q.h - 1]];
  return cs.some(function (c) {
    var d1 = Math.abs(s[0] - c[0]) + Math.abs(s[1] - c[1]), d2 = Math.abs(t[0] - c[0]) + Math.abs(t[1] - c[1]);
    return ( (d1 === 1) && (d2 === 1) );
  });
}

function sJob(B, pi, x) {
  var e = SZ.invS(B, pi, x);
  if (e !== null) { return null; }
  return SZ.S(B, pi, x);
}

//----------------------------------------------------------------------------
// W jobs
//----------------------------------------------------------------------------

var TRACE = !!process.env.TRACE;
function tr(m) { if (TRACE) { console.error(m); } }
var wmemo = new Map();
// A child W must not be trapped; rules treat a trapped child as "not this
// rule" (geometric, colour-independent).
function childOK(Q, s, t) { return !( process.env.NOTRAP && trapped(Q, s, t) ); }
function W(Q, s, t, p, q) {
  tr("W " + JSON.stringify([Q, s, t, p, q]));
  if ( !shapeOK(Q) || [s, t, p, q].some(function (z) { return !inB(Q, z); }) ) { return fail("W invariant", { Q: Q, s: s, t: t, p: p, q: q }); }
  var R = recog(Q, p, q);
  if (R === null) { return fail("W layout", { Q: Q, s: s, t: t, p: p, q: q }); }
  if ( process.env.EVENW && !even(Q) ) { return fail("W odd area", { Q: Q, s: s, t: t, p: p, q: q }); }
  if ( process.env.NOTRAP && trapped(Q, s, t) ) { st("W trapped"); return false; }
  if (LZ(Q)) {
    var ok = ( twoFeasible(Q, s, p, q, t) || twoFeasible(Q, s, q, p, t) );
    st( ok ? ("W leaf " + R.L) : ("W leaf bad " + R.L) );
    return ok;
  }
  var key = [Q.w, Q.h, (Q.x0 + Q.y0) & 1].concat([s, t, p, q].map(function (z) { return (z[0] - Q.x0) + "_" + (z[1] - Q.y0); })).join(",");
  if (wmemo.has(key)) { return wmemo.get(key); }
  wmemo.set(key, false);
  var r = wTry(Q, s, t, p, q, R);
  wmemo.set(key, r);
  return r;
}

// Try the rules in order (in the layout's frame and, for O and P, in the
// other frames of the same layout); first geometrically valid rule decides.
function wTry(Q, s, t, p, q, R0) {
  var frames = [];
  for (var k = 0; k < 4; k++) { for (var sw = 0; sw < 2; sw++) {
    var F = frame(Q, k, sw === 1), a = F.fr(p), b = F.fr(q), cs = layCands(R0.L, F.U, F.V);
    if ( cs[0].some(function (z) { return eqf(z, a); }) && cs[1].some(function (z) { return eqf(z, b); }) ) { frames.push({ F: F, P: p, Qp: q }); }
    else if ( cs[0].some(function (z) { return eqf(z, b); }) && cs[1].some(function (z) { return eqf(z, a); }) ) { frames.push({ F: F, P: q, Qp: p }); }
  } }
  // Separation (any frame).
  for (var i = 0; i < frames.length; i++) {
    var res = wSep(Q, s, t, frames[i]);
    if (res !== null) { return res; }
  }
  for (var j = 0; j < frames.length; j++) {
    var res2 = wRules(Q, s, t, R0.L, frames[j]);
    if (res2 !== null) { return res2; }
  }
  return fail("W no plan " + R0.L + " " + Math.max(Q.w, Q.h) + "x" + Math.min(Q.w, Q.h), { Q: Q, s: s, t: t, p: p, q: q });
}

function wSep(Q, s, t, fr) {
  var F = fr.F, U = F.U, V = F.V, sf = F.fr(s), tf = F.fr(t), pf = F.fr(fr.P), qf = F.fr(fr.Qp);
  var axes = [0, 1];
  for (var ai = 0; ai < 2; ai++) {
    var ax = axes[ai], Lx = ( ax ? V : U ), cs = mids(Lx);
    for (var i = 0; i < cs.length; i++) {
      var c = cs[i], side = function (z) { return ( (ax ? z[1] : z[0]) < c ) ? 0 : 1; };
      if ( (side(sf) === side(tf)) || (side(pf) === side(qf)) ) { continue; }
      var lo = ( ax ? F.box(0, U, 0, c) : F.box(0, c, 0, V) ), hi = ( ax ? F.box(0, U, c, V) : F.box(c, U, 0, V) );
      if ( !shapeOK(lo) || !shapeOK(hi) ) { continue; }
      var e0 = ( (side(sf) === 0) ? s : t ), e1 = ( (side(sf) === 0) ? t : s ), p0 = ( (side(pf) === 0) ? fr.P : fr.Qp ), p1 = ( (side(pf) === 0) ? fr.Qp : fr.P );
      var okc = [[lo, e0], [hi, e1]].every(function (z) { return ( even(z[0]) || (col(z[1]) === ((z[0].x0 + z[0].y0) & 1)) ); });
      if (!okc) { continue; }
      st("W sep");
      if ( !compat(lo, p0, e0) || !compat(hi, p1, e1) ) { return false; }
      var a = sJob(lo, p0, e0), b = sJob(hi, p1, e1);
      if ( (a === null) || (b === null) ) { return fail("W sep S invariant", { Q: Q, s: s, t: t }); }
      return ( a && b );
    }
  }
  return null;
}

// Pick the cell of a frame pair with colour cl.
function pk(F, list, cl) { for (var i = 0; i < list.length; i++) { var z = F.to(list[i][0], list[i][1]); if (col(z) === cl) { return z; } } return null; }
function blocked(F, s, t, list) { return list.some(function (z) { return ( eqf(F.fr(s), z) || eqf(F.fr(t), z) ); }); }

function cjob(B, a, b) { return ( invC(B, a, b) === null ); }

function wRules(Q, s, t, L, fr) {
  var F = fr.F, U = F.U, V = F.V, sf = F.fr(s), tf = F.fr(t), P = fr.P, Qp = fr.Qp, i, j, c, r;
  var cu = mids(U), cv = mids(V);
  var both = function (f) { return ( f(sf) && f(tf) ); };
  var box = function (u0, u1, v0, v1) { return F.box(u0, u1, v0, v1); };
  var okShape = function () {
    for (var z = 0; z < arguments.length; z++) { if ( !shapeOK(arguments[z]) || (process.env.EVENW && !even(arguments[z])) ) { return false; } }
    return true;
  };
  // Generic peel on the right: C on [c,U) x [0,V) from a junction on its
  // left side to port P (at the right side bottom), new port on the left
  // part's right side; jEnd 0: junction near the bottom, 1: near the top.
  function peelRight(c, jEnd, Lchild) {
    var lst = ( jEnd ? [[c - 1, V - 1], [c - 1, V - 2]] : [[c - 1, 0], [c - 1, 1]] );
    if (blocked(F, s, t, lst)) { return null; }
    var Rb = box(c, U, 0, V), Lb = box(0, c, 0, V);
    if ( !okShape(Rb, Lb) || !childOK(Lb, s, t) ) { return null; }
    var np = pk(F, lst, ( even(Rb) ? col(P) : (1 - col(P)) ));
    var j0 = F.to(F.fr(np)[0] + 1, F.fr(np)[1]);
    st("W " + L + " peelR" + jEnd);
    if (!cjob(Rb, j0, P)) { return false; }
    return W(Lb, s, t, np, Qp);
  }
  // Peel on the left: C on [0,c) x [0,V) from port Qp to a junction on its
  // right side (jEnd as above); new port on the right part's left side.
  function peelLeft(c, jEnd) {
    var lst = ( jEnd ? [[c, V - 1], [c, V - 2]] : [[c, 0], [c, 1]] );
    if (blocked(F, s, t, lst)) { return null; }
    var Lb = box(0, c, 0, V), Rb = box(c, U, 0, V);
    if ( !okShape(Rb, Lb) || !childOK(Rb, s, t) ) { return null; }
    var np = pk(F, lst, ( even(Lb) ? col(Qp) : (1 - col(Qp)) ));
    var j0 = F.to(F.fr(np)[0] - 1, F.fr(np)[1]);
    st("W " + L + " peelL" + jEnd);
    if (!cjob(Lb, Qp, j0)) { return false; }
    return W(Rb, s, t, P, np);
  }
  // Peel on the top: C on [0,U) x [r,V) from Qp to a junction on its bottom
  // side (jEnd 0: near the left, 1: near the right); new port below.
  function peelTop(r, jEnd) {
    var lst = ( jEnd ? [[U - 1, r - 1], [U - 2, r - 1]] : [[0, r - 1], [1, r - 1]] );
    if (blocked(F, s, t, lst)) { return null; }
    var Tb = box(0, U, r, V), Bb = box(0, U, 0, r);
    if ( !okShape(Tb, Bb) || !childOK(Bb, s, t) ) { return null; }
    var np = pk(F, lst, ( even(Tb) ? col(Qp) : (1 - col(Qp)) ));
    var j0 = F.to(F.fr(np)[0], F.fr(np)[1] + 1);
    st("W " + L + " peelT" + jEnd);
    if (!cjob(Tb, Qp, j0)) { return false; }
    return W(Bb, s, t, P, np);
  }
  // Peel on the bottom: C on [0,U) x [0,r) from P to a junction on its top
  // side; new port above.
  function peelBottom(r, jEnd) {
    var lst = ( jEnd ? [[U - 1, r], [U - 2, r]] : [[0, r], [1, r]] );
    if (blocked(F, s, t, lst)) { return null; }
    var Bb = box(0, U, 0, r), Tb = box(0, U, r, V);
    if ( !okShape(Tb, Bb) || !childOK(Tb, s, t) ) { return null; }
    var np = pk(F, lst, ( even(Bb) ? col(P) : (1 - col(P)) ));
    var j0 = F.to(F.fr(np)[0], F.fr(np)[1] - 1);
    st("W " + L + " peelB" + jEnd);
    if (!cjob(Bb, P, j0)) { return false; }
    return W(Tb, s, t, np, Qp);
  }
  var res;
  if (L === "O") {
    // zoomBL: ends in [0,c) x [0,r).
    for (i = 0; i < cu.length; i++) { for (j = 0; j < cv.length; j++) {
      c = cu[i]; r = cv[j];
      if (!both(function (z) { return ( (z[0] < c) && (z[1] < r) ); })) { continue; }
      var l1 = [[c - 1, 0], [c - 1, 1]], l2 = [[0, r - 1], [1, r - 1]];
      if ( blocked(F, s, t, l1) || blocked(F, s, t, l2) ) { continue; }
      var Rb = box(c, U, 0, V), TL = box(0, c, r, V), Qb = box(0, c, 0, r);
      if ( !okShape(Rb, TL, Qb) || !childOK(Qb, s, t) ) { continue; }
      var f1 = pk(F, l1, ( even(Rb) ? col(P) : (1 - col(P)) )), f2 = pk(F, l2, ( even(TL) ? col(Qp) : (1 - col(Qp)) ));
      st("W O zoomBL");
      if ( !cjob(Rb, F.to(c, F.fr(f1)[1]), P) || !cjob(TL, Qp, F.to(F.fr(f2)[0], r)) ) { return false; }
      return W(Qb, s, t, f1, f2);
    } }
    // zoomTR: ends in [c,U) x [r,V).
    for (i = 0; i < cu.length; i++) { for (j = 0; j < cv.length; j++) {
      c = cu[i]; r = cv[j];
      if (!both(function (z) { return ( (z[0] >= c) && (z[1] >= r) ); })) { continue; }
      var m1 = [[c, V - 1], [c, V - 2]], m2 = [[U - 1, r], [U - 2, r]];
      if ( blocked(F, s, t, m1) || blocked(F, s, t, m2) ) { continue; }
      var Lb2 = box(0, c, 0, V), BR = box(c, U, 0, r), Qb2 = box(c, U, r, V);
      if ( !okShape(Lb2, BR, Qb2) || !childOK(Qb2, s, t) ) { continue; }
      var g1 = pk(F, m1, ( even(Lb2) ? col(Qp) : (1 - col(Qp)) )), g2 = pk(F, m2, ( even(BR) ? col(P) : (1 - col(P)) ));
      st("W O zoomTR");
      if ( !cjob(Lb2, Qp, F.to(c - 1, F.fr(g1)[1])) || !cjob(BR, P, F.to(F.fr(g2)[0], r - 1)) ) { return false; }
      return W(Qb2, s, t, g2, g1);
    } }
    // zoomPBR: ends in [c,U) x [0,r) (with P).
    for (i = 0; i < cu.length; i++) { for (j = 0; j < cv.length; j++) {
      c = cu[i]; r = cv[j];
      if (!both(function (z) { return ( (z[0] >= c) && (z[1] < r) ); })) { continue; }
      var n1 = [[c - 1, V - 1], [c - 1, V - 2]], n2 = [[c, r - 1], [c + 1, r - 1]];
      if (blocked(F, s, t, n2)) { continue; }
      var Lb3 = box(0, c, 0, V), TR = box(c, U, r, V), Qb3 = box(c, U, 0, r);
      if ( !okShape(Lb3, TR, Qb3) || !childOK(Qb3, s, t) ) { continue; }
      var h1 = pk(F, n1, ( even(Lb3) ? (1 - col(Qp)) : col(Qp) ));
      var h1r = F.to(c, F.fr(h1)[1]);
      var h2 = pk(F, n2, ( even(TR) ? col(h1r) : (1 - col(h1r)) ));
      st("W O zoomPBR");
      if ( !cjob(Lb3, Qp, h1) || !cjob(TR, h1r, F.to(F.fr(h2)[0], r)) ) { return false; }
      return W(Qb3, s, t, P, h2);
    } }
    for (i = 0; i < cu.length; i++) {
      c = cu[i];
      if (both(function (z) { return (z[0] < c); })) { res = peelRight(c, 0, "O"); if (res !== null) { return res; } }
    }
    for (i = 0; i < cu.length; i++) {
      c = cu[i];
      if (both(function (z) { return (z[0] >= c); })) { res = peelLeft(c, 1); if (res !== null) { return res; } }
    }
    return null;
  }
  if (L === "P") {
    for (i = 0; i < cu.length; i++) {
      c = cu[i];
      if (both(function (z) { return (z[0] < c); })) { res = peelRight(c, 0, "P"); if (res !== null) { return res; } }
      if (both(function (z) { return (z[0] >= c); })) { res = peelLeft(c, 1); if (res !== null) { return res; } }
    }
    for (j = 0; j < cv.length; j++) {
      r = cv[j];
      if (both(function (z) { return (z[1] < r); })) { res = peelTop(r, 0); if (res !== null) { return res; } }
      if (both(function (z) { return (z[1] >= r); })) { res = peelBottom(r, 1); if (res !== null) { return res; } }
    }
    return null;
  }
  // S: P at the bottom-left, Qp at the bottom-right (both on the bottom side).
  for (i = 0; i < cu.length; i++) {
    c = cu[i];
    if (both(function (z) { return (z[0] < c); })) {
      // C on the right part from Qp to a junction near its top-left.
      var lst1 = [[c - 1, V - 1], [c - 1, V - 2]];
      if (!blocked(F, s, t, lst1)) {
        var Rb4 = box(c, U, 0, V), Lb4 = box(0, c, 0, V);
        if ( okShape(Rb4, Lb4) && childOK(Lb4, s, t) ) {
          var np1 = pk(F, lst1, ( even(Rb4) ? col(Qp) : (1 - col(Qp)) ));
          st("W S peelR");
          if (!cjob(Rb4, F.to(c, F.fr(np1)[1]), Qp)) { return false; }
          return W(Lb4, s, t, P, np1);
        }
      }
    }
    if (both(function (z) { return (z[0] >= c); })) {
      var lst2 = [[c, V - 1], [c, V - 2]];
      if (!blocked(F, s, t, lst2)) {
        var Lb5 = box(0, c, 0, V), Rb5 = box(c, U, 0, V);
        if ( okShape(Rb5, Lb5) && childOK(Rb5, s, t) ) {
          var np2 = pk(F, lst2, ( even(Lb5) ? col(P) : (1 - col(P)) ));
          st("W S peelL");
          if (!cjob(Lb5, P, F.to(c - 1, F.fr(np2)[1]))) { return false; }
          return W(Rb5, s, t, np2, Qp);
        }
      }
    }
  }
  // lift: ends in [0,U) x [r,V): two C below, S above (r from 4 when FLEXLIFT).
  var rl = ( process.env.FLEXLIFT ? (function () { var o = []; for (var z = 4; z + 4 <= V; z++) { o.push(z); } return cv.concat(o.filter(function (z) { return cv.indexOf(z) < 0; })); })() : cv );
  for (j = 0; j < rl.length; j++) { for (i = 0; i < cu.length; i++) {
    r = rl[j]; c = cu[i];
    if (!both(function (z) { return (z[1] >= r); })) { continue; }
    var k1 = [[0, r], [1, r]], k2 = [[U - 1, r], [U - 2, r]];
    if ( blocked(F, s, t, k1) || blocked(F, s, t, k2) ) { continue; }
    var BL = box(0, c, 0, r), BR2 = box(c, U, 0, r), Tb2 = box(0, U, r, V);
    if ( !okShape(BL, BR2, Tb2) || !childOK(Tb2, s, t) ) { continue; }
    if ( process.env.SDIST && ((Math.min(sf[1], tf[1]) - r) < Number(process.env.SDIST)) ) { continue; }
    var u1 = pk(F, k1, ( even(BL) ? col(P) : (1 - col(P)) )), u2 = pk(F, k2, ( even(BR2) ? col(Qp) : (1 - col(Qp)) ));
    st("W S lift");
    if ( !cjob(BL, P, F.to(F.fr(u1)[0], r - 1)) || !cjob(BR2, Qp, F.to(F.fr(u2)[0], r - 1)) ) { return false; }
    return W(Tb2, s, t, u1, u2);
  } }
  return null;
}

//----------------------------------------------------------------------------
// T jobs
//----------------------------------------------------------------------------

function invT(B, s, t) {
  if (!shapeOK(B)) { return "shape"; }
  if ( !inB(B, s) || !inB(B, t) || same(s, t) ) { return "cells"; }
  if (!compat(B, s, t)) { return "colour"; }
  return null;
}

var tmemo = new Map();
function T(B, s, t) {
  if (invT(B, s, t) !== null) { return fail("T invariant", { B: B, s: s, t: t }); }
  if (LS(B)) { st("T leaf"); return true; }
  var key = [B.w, B.h, (B.x0 + B.y0) & 1, s[0] - B.x0, s[1] - B.y0, t[0] - B.x0, t[1] - B.y0].join(",");
  if (tmemo.has(key)) { return tmemo.get(key); }
  tmemo.set(key, false);
  var r = Trun(B, s, t);
  tmemo.set(key, r);
  if (!r) { fail("T no plan " + Math.max(B.w, B.h) + "x" + Math.min(B.w, B.h), { B: B, s: s, t: t }); }
  return r;
}

function Trun(B, s, t) {
  var k, sw, i, j;
  // Separation.
  for (sw = 0; sw < 2; sw++) {
    var F = frame(B, 0, sw === 1), U = F.U, V = F.V, sf = F.fr(s), tf = F.fr(t), cs = mids(U);
    for (i = 0; i < cs.length; i++) {
      var c = cs[i];
      if ( (sf[0] < c) === (tf[0] < c) ) { continue; }
      var Lb = F.box(0, c, 0, V), Rb = F.box(c, U, 0, V);
      if ( !shapeOK(Lb) || !shapeOK(Rb) ) { continue; }
      var lo = ( (sf[0] < c) ? s : t ), hi = ( (sf[0] < c) ? t : s );
      var vs = [0, 1, V - 1, V - 2];
      for (j = 0; j < 4; j++) {
        var j0 = F.to(c - 1, vs[j]), j1 = F.to(c, vs[j]);
        if ( same(j0, lo) || same(j1, hi) || !compat(Lb, j0, lo) || !compat(Rb, j1, hi) ) { continue; }
        st("T sep");
        return ( SZ.S(Lb, j0, lo) && SZ.S(Rb, j1, hi) );
      }
    }
  }
  // Zoom into an O layout, both colour bits.
  for (k = 0; k < 4; k++) { for (sw = 0; sw < 2; sw++) {
    var G = frame(B, k, sw === 1), GU = G.U, GV = G.V, gs = G.fr(s), gt = G.fr(t), cu = mids(GU), cv = mids(GV);
    for (i = 0; i < cu.length; i++) { for (j = 0; j < cv.length; j++) {
      var c2 = cu[i], r2 = cv[j];
      if ( (gs[0] >= c2) || (gt[0] >= c2) || (gs[1] >= r2) || (gt[1] >= r2) ) { continue; }
      var Qb = G.box(0, c2, 0, r2), Ri = G.box(c2, GU, 0, GV), TL = G.box(0, c2, r2, GV);
      if ( !shapeOK(Qb) || !shapeOK(Ri) || !shapeOK(TL) || !even(Qb) ) { continue; }
      if ( even(B) && ( !even(Ri) || !even(TL) ) ) { continue; }
      if ( blocked(G, s, t, [[c2 - 1, 0], [c2 - 1, 1], [0, r2 - 1], [1, r2 - 1]]) ) { continue; }
      if (!childOK(Qb, s, t)) { continue; }
      for (var a = 0; a < 2; a++) {
        var G1 = pk(G, [[c2, 0], [c2, 1]], a), b2 = ( even(Ri) ? (1 - a) : a ), G2 = pk(G, [[c2, GV - 1], [c2, GV - 2]], b2);
        var H1 = G.to(c2 - 1, G.fr(G2)[1]), b3 = ( even(TL) ? (1 - col(H1)) : col(H1) ), H2 = pk(G, [[0, r2], [1, r2]], b3);
        if ( !cjob(Ri, G1, G2) || !cjob(TL, H1, H2) ) { continue; }
        if (W(Qb, s, t, G.to(c2 - 1, G.fr(G1)[1]), G.to(G.fr(H2)[0], r2 - 1))) { st("T zoom"); return true; }
      }
    } }
  } }
  // U-turn into an S layout, both colour bits.
  for (sw = 0; sw < 2; sw++) {
    for (var side = 0; side < 2; side++) {
      var H = frame(B, ( side ? 2 : 0 ), sw === 1), HU = H.U, HV = H.V, hs = H.fr(s), ht = H.fr(t), cv2 = mids(HV);
      for (j = 0; j < cv2.length; j++) {
        var r3 = cv2[j];
        if ( (hs[1] < r3) || (ht[1] < r3) ) { continue; }
        // ends above r3; strip below is the C job.
        var Sb = H.box(0, HU, 0, r3), Ab = H.box(0, HU, r3, HV);
        if ( !shapeOK(Sb) || !shapeOK(Ab) ) { continue; }
        if ( even(B) && ( !even(Sb) || !even(Ab) ) ) { continue; }
        if ( process.env.EVENW && !even(Ab) ) { continue; }
        if ( blocked(H, s, t, [[0, r3], [1, r3], [HU - 1, r3], [HU - 2, r3]]) ) { continue; }
        if ( process.env.SDIST && ((Math.min(hs[1], ht[1]) - r3) < Number(process.env.SDIST)) ) { continue; }
        if (!childOK(Ab, s, t)) { continue; }
        if ( process.env.SWIDE && (HU < HV - r3) ) { continue; }
        for (var a2 = 0; a2 < 2; a2++) {
          var J1 = pk(H, [[0, r3 - 1], [1, r3 - 1]], a2), b4 = ( even(Sb) ? (1 - a2) : a2 ), J2 = pk(H, [[HU - 1, r3 - 1], [HU - 2, r3 - 1]], b4);
          if (!cjob(Sb, J1, J2)) { continue; }
          if (W(Ab, s, t, H.to(H.fr(J1)[0], r3), H.to(H.fr(J2)[0], r3))) { st("T uturn"); return true; }
        }
      }
    }
  }
  return false;
}

//----------------------------------------------------------------------------
// Enumeration
//----------------------------------------------------------------------------

if (process.env.STATE) {
  var A0 = JSON.parse(process.env.STATE);
  var orig = SZ.st;
  console.log("result", W(A0[0], A0[1], A0[2], A0[3], A0[4]));
  process.exit(0);
}
var t0 = Date.now(), cnt = 0;
for (var w = 4; w <= N; w++) {
  for (var h = 4; h <= N; h++) {
    if ( (w > 3 * h) || (h > 3 * w) ) { continue; }
    if ( ONLY && !ONLY.some(function (z) { return ( (z[0] === w) && (z[1] === h) ); }) ) { continue; }
    if ( process.env.MAXASP && (2 * Math.max(w, h) > Number(process.env.MAXASP) * 2 * Math.min(w, h)) ) { continue; }
    for (var par = 0; par < 2; par++) {
      var B = { x0: par, y0: 0, w: w, h: h }, n = w * h, cells = [];
      for (var ii = 0; ii < n; ii++) { cells.push([par + (ii % w), Math.floor(ii / w)]); }
      if (MODE === "T") {
        for (var i1 = 0; i1 < n; i1++) { for (var i2 = i1 + 1; i2 < n; i2++) {
          if (invT(B, cells[i1], cells[i2]) !== null) { continue; }
          cnt++;
          T(B, cells[i1], cells[i2]);
        } }
      } else {
        if ( process.env.EVENW && !even(B) ) { continue; }
        // All states of one layout in the frame of corner 0 (other frames are
        // symmetric images): ports by colour, ends off the candidates.
        var F0 = frame(B, 0, false), lc = layCands(MODE, F0.U, F0.V);
        var c0 = lc[0].map(function (z) { return F0.to(z[0], z[1]); }), c1 = lc[1].map(function (z) { return F0.to(z[0], z[1]); });
        for (var j1 = 0; j1 < n; j1++) { for (var j2 = j1 + 1; j2 < n; j2++) {
          var s1 = cells[j1], t1 = cells[j2];
          if ( c0.concat(c1).some(function (z) { return ( same(z, s1) || same(z, t1) ); }) ) { continue; }
          if ( process.env.NOTRAP && trapped(B, s1, t1) ) { continue; }
          if ( (MODE === "S") && process.env.SDIST && (Math.min(F0.fr(s1)[1], F0.fr(t1)[1]) < Number(process.env.SDIST)) ) { continue; }
          if ( (MODE === "S") && process.env.SWIDE && (F0.U < F0.V) ) { continue; }
          cnt++;
          var okw = false, cols = [];
          if (process.env.CLASSES) {
            if (col(s1) !== col(t1)) { cols = [[0, 1], [1, 0]]; } else { cols = [[1 - col(s1), 1 - col(s1)]]; }
          } else { cols = [[0, 0], [0, 1], [1, 0], [1, 1]]; }
          for (var ci = 0; (ci < cols.length) && !okw; ci++) {
            var ca = cols[ci][0], cb = cols[ci][1];
            var pp = ( (col(c0[0]) === ca) ? c0[0] : c0[1] ), qq = ( (col(c1[0]) === cb) ? c1[0] : c1[1] );
            if (W(B, s1, t1, pp, qq)) { okw = true; }
          }
          if (!okw) { fail("all-states " + MODE + " " + Math.max(w, h) + "x" + Math.min(w, h), { B: B, s: s1, t: t1 }); }
        } }
      }
    }
  }
}
var fl = {};
SZ.fails.forEach(function (v, k) { fl[k] = v; });
console.log(JSON.stringify({ N: N, mode: MODE, count: cnt, stats: SZ.stats, fails: fl, secs: (Date.now() - t0) / 1000 }, null, 1));
