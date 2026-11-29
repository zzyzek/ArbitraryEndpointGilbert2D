// SPDX-License-Identifier: CC0-1.0
//
// tw2_rule.js
//
// Both ends interior, with general two-path jobs. On top of sz_rule.js (S, Z
// and the corner jobs C):
//
//   T  one path s -> t; sides >= 4, aspect <= 3, compatible.
//   W  two paths; sides >= 4, aspect <= 3; ports p, q within distance 1 of
//      two different corners; ends s, t anywhere else; each end joined to
//      one port (either pairing).
//
// Rules (cuts in the middle third; geometry depends on the box, the ends and
// their colours, and on the corners of the ports, never on the port colours):
//
//   T sep    a cut with s, t on different sides: S on each side, joined at a
//            junction at either end of the cut line.
//   T uturn  s, t on one side A of a cut: C on the other side between the
//            two ends of the cut line, W on A with ports next to them.
//   W sep    a cut with s and one port on one side, t and the other port on
//            the other side: S on each side.
//   W peel   s, t on one side A of a cut whose other side holds exactly one
//            port: C on the other side from that port to a junction at one
//            end of the cut line (not at the port's corner), W on A with the
//            new port next to the junction.
//
// usage: MODE=T|W node tw2_rule.js MAXSIDE
//
"use strict";

var SZ = require("./sz_rule.js");
var col = SZ.col, same = SZ.same, inB = SZ.inB, shapeOK = SZ.shapeOK, even = SZ.even, compat = SZ.compat,
    frame = SZ.frame, cuts = SZ.cuts, nearMid = SZ.nearMid, invC = SZ.invC, LS = SZ.LS, LZ = SZ.LZ,
    twoFeasible = SZ.twoFeasible, st = SZ.st, fail = SZ.fail, cornerOf = SZ.cornerOf;

var N = Number(process.argv[2] || 10), MODE = process.env.MODE || "T";

// Parts of B for a cut of axis ax (false: vertical, at x0 + c) after c.
function parts(B, ax, c) {
  return ( ax ? [{ x0: B.x0, y0: B.y0, w: B.w, h: c }, { x0: B.x0, y0: B.y0 + c, w: B.w, h: B.h - c }]
              : [{ x0: B.x0, y0: B.y0, w: c, h: B.h }, { x0: B.x0 + c, y0: B.y0, w: B.w - c, h: B.h }] );
}
function len(B, ax) { return ( ax ? B.h : B.w ); }
function wid(B, ax) { return ( ax ? B.w : B.h ); }
// Cell on the low side (lo) of the cut line at position k along the line.
function cutCell(B, ax, c, k, hi) {
  var a = ( hi ? c : c - 1 );
  return ( ax ? [B.x0 + k, B.y0 + a] : [B.x0 + a, B.y0 + k] );
}
function candidates(B, ax) { var L = len(B, ax), out = []; cuts(L).forEach(function (c) { if (nearMid(c, L)) { out.push(c); } }); return out; }
function sideOf(B, ax, c, p) { return ( (ax ? (p[1] - B.y0) : (p[0] - B.x0)) < c ) ? 0 : 1; }

//----------------------------------------------------------------------------
// T
//----------------------------------------------------------------------------

function invT(B, s, t) {
  if (!shapeOK(B)) { return "shape"; }
  if ( !inB(B, s) || !inB(B, t) || same(s, t) ) { return "cells"; }
  if (!compat(B, s, t)) { return "colour"; }
  return null;
}

function axesOf(B) { return ( (B.h > B.w) ? [true, false] : [false, true] ); }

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

var ALLF = [];
function Trun(B, s, t) {
  var rr = Trun0(B, s, t);
  if ( (rr === false) && process.env.ALLFAIL && (ALLF.length < 400) ) { ALLF.push([B.w, B.h, s[0] - B.x0, s[1] - B.y0, t[0] - B.x0, t[1] - B.y0]); }
  return rr;
}
function Trun0(B, s, t) {
  var axs = axesOf(B), o, i, k;
  // Separation.
  for (o = 0; o < 2; o++) {
    var ax = axs[o], cs = candidates(B, ax);
    for (i = 0; i < cs.length; i++) {
      var c = cs[i], P = parts(B, ax, c);
      if ( !shapeOK(P[0]) || !shapeOK(P[1]) ) { continue; }
      var ss = sideOf(B, ax, c, s), ts = sideOf(B, ax, c, t);
      if (ss === ts) { continue; }
      var lo = ( (ss === 0) ? s : t ), hi = ( (ss === 0) ? t : s ), W0 = wid(B, ax), ks = [0, 1, W0 - 1, W0 - 2];
      for (k = 0; k < 4; k++) {
        var j0 = cutCell(B, ax, c, ks[k], false), j1 = cutCell(B, ax, c, ks[k], true);
        if ( same(j0, lo) || same(j1, hi) || !compat(P[0], j0, lo) || !compat(P[1], j1, hi) ) { continue; }
        st("T sep");
        return ( SZ.S(P[0], j0, lo) && SZ.S(P[1], j1, hi) );
      }
    }
  }
  // Zoom: s, t in the quadrant [0,c) x [0,r) of the frame of a corner.
  var zr = tZoom(B, s, t);
  if (zr !== null) { return zr; }
  // U-turn: s, t on side A; the other side is a C job between the two ends.
  for (o = 0; o < 2; o++) {
    var ax2 = axs[o], cs2 = candidates(B, ax2);
    for (i = 0; i < cs2.length; i++) {
      var c2 = cs2[i], P2 = parts(B, ax2, c2);
      if ( !shapeOK(P2[0]) || !shapeOK(P2[1]) ) { continue; }
      var sA = sideOf(B, ax2, c2, s);
      if (sA !== sideOf(B, ax2, c2, t)) { continue; }
      var A = P2[sA], R = P2[1 - sA], Wd = wid(B, ax2), aHi = (sA === 1);
      // Candidate port cells in A next to the two ends of the cut line.
      var candA = [0, 1, Wd - 1, Wd - 2].map(function (kk) { return cutCell(B, ax2, c2, kk, aHi); });
      if ( candA.some(function (p) { return ( same(p, s) || same(p, t) ); }) ) { continue; }
      if ( even(B) && (!even(A) || !even(R)) ) { continue; }
      var res = tryUturn(B, s, t, ax2, c2, A, R, aHi, Wd);
      if (res !== null) { return res; }
    }
  }
  return fail("T no plan " + Math.max(B.w, B.h) + "x" + Math.min(B.w, B.h), { B: B, s: s, t: t });
}

// Zoom in the frame of corner k (both orientations), both colour bits.
function tZoom(B, s, t) {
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
          if ( bad.some(function (p) { return ( ((p[0] === sf[0]) && (p[1] === sf[1])) || ((p[0] === tf[0]) && (p[1] === tf[1])) ); }) ) { continue; }
          for (var a = 0; a < 2; a++) {
            var G1 = ( (col(F.to(c, 0)) === a) ? F.to(c, 0) : F.to(c, 1) );
            var b2 = ( even(Ri) ? (1 - a) : a ), G2 = ( (col(F.to(c, V - 1)) === b2) ? F.to(c, V - 1) : F.to(c, V - 2) );
            var H1 = F.to(c - 1, F.fr(G2)[1]);
            var b3 = ( even(TL) ? (1 - col(H1)) : col(H1) ), H2 = ( (col(F.to(0, r)) === b3) ? F.to(0, r) : F.to(1, r) );
            var E1 = F.to(c - 1, F.fr(G1)[1]), E2 = F.to(F.fr(H2)[0], r - 1);
            if ( (invC(Ri, G1, G2) !== null) || (invC(TL, H1, H2) !== null) ) { continue; }
            if (Wq(Q, s, t, E1, E2)) { st("T zoom"); return true; }
          }
        }
      }
    }
  }
  return null;
}

// Try both colour bits of a U-turn.
function tryUturn(B, s, t, ax, c, A, R, aHi, Wd) {
  var any = false;
  for (var a = 0; a < 2; a++) {
    var r0 = cutCell(B, ax, c, 0, !aHi), r1 = cutCell(B, ax, c, 1, !aHi);
    var g1 = ( (col(r0) === a) ? r0 : r1 );
    var b2 = ( even(R) ? (1 - a) : a );
    var r2 = cutCell(B, ax, c, Wd - 1, !aHi), r3 = cutCell(B, ax, c, Wd - 2, !aHi);
    var g2 = ( (col(r2) === b2) ? r2 : r3 );
    if (invC(R, g1, g2) !== null) { continue; }
    any = true;
    var f = function (g) { var d = ( aHi ? 1 : -1 ); return ( ax ? [g[0], g[1] + d] : [g[0] + d, g[1]] ); };
    var p1 = f(g1), p2 = f(g2);
    if (Wq(A, s, t, p1, p2)) { st("T uturn"); return true; }
  }
  return ( any ? null : null );
}

//----------------------------------------------------------------------------
// W
//----------------------------------------------------------------------------

function invW(Q, s, t, p, q) {
  if (!shapeOK(Q)) { return "shape"; }
  var cells = [s, t, p, q];
  if ( cells.some(function (z) { return !inB(Q, z); }) ) { return "outside"; }
  for (var i = 0; i < 4; i++) { for (var j = i + 1; j < 4; j++) { if (same(cells[i], cells[j])) { return "repeat"; } } }
  var kp = cornerOf(Q, p), kq = cornerOf(Q, q);
  if ( (kp < 0) || (kq < 0) || (kp === kq) ) { return "ports"; }
  return null;
}

// Candidate cells of a port: the cells within distance 1 of its corner.
function portCands(Q, p) {
  var k = cornerOf(Q, p), x = ( (k & 1) ? (Q.x0 + Q.w - 1) : Q.x0 ), y = ( (k & 2) ? (Q.y0 + Q.h - 1) : Q.y0 ),
      dx = ( (k & 1) ? -1 : 1 ), dy = ( (k & 2) ? -1 : 1 );
  return [[x, y], [x + dx, y], [x, y + dy]];
}

function wPlan(Q, s, t, p, q) { var all = wPlans(Q, s, t, p, q); return ( (all.length > 0) ? all[0] : null ); }
function wPlans(Q, s, t, p, q) {
  var axs = axesOf(Q), o, i, k, out = [];
  for (o = 0; o < 2; o++) {
    var ax = axs[o], cs = candidates(Q, ax);
    for (i = 0; i < cs.length; i++) {
      var c = cs[i], P = parts(Q, ax, c);
      if ( !shapeOK(P[0]) || !shapeOK(P[1]) ) { continue; }
      var ss = sideOf(Q, ax, c, s), ts = sideOf(Q, ax, c, t), ps = sideOf(Q, ax, c, p), qs = sideOf(Q, ax, c, q);
      if ( (ss !== ts) && (ps !== qs) ) {
        // An odd part needs its end to have the majority colour (the end's
        // colour is fixed; the port colours come from the bit).
        var okc = [[P[ss], s], [P[ts], t]].every(function (z) {
          var Bz = z[0];
          return ( even(Bz) || (col(z[1]) === ((Bz.x0 + Bz.y0) & 1)) );
        });
        if (!okc) { continue; }
        out.push({ kind: "sep", ax: ax, c: c, P: P, ss: ss, ts: ts });
      }
    }
  }
  for (o = 0; o < 2; o++) {
    var ax2 = axs[o], cs2 = candidates(Q, ax2);
    for (i = 0; i < cs2.length; i++) {
      var c2 = cs2[i], P2 = parts(Q, ax2, c2);
      if ( !shapeOK(P2[0]) || !shapeOK(P2[1]) ) { continue; }
      var sA = sideOf(Q, ax2, c2, s);
      if (sA !== sideOf(Q, ax2, c2, t)) { continue; }
      var pS = sideOf(Q, ax2, c2, p), qS = sideOf(Q, ax2, c2, q);
      var onB = ( ((pS !== sA) ? 1 : 0) + ((qS !== sA) ? 1 : 0) );
      if (onB !== 1) { continue; }
      var bp = ( (pS !== sA) ? p : q ), kp = ( (pS !== sA) ? q : p ), Bs = P2[1 - sA], A = P2[sA];
      if ( !even(Bs) && !even(Q) ) { /* odd strip in an odd box: allowed, colours decide */ }
      var Wd = wid(Q, ax2), aHi = (sA === 1);
      for (var e = 0; e < 2; e++) {
        // Junction end e: 0 = low end of the cut line, 1 = high end.
        var jc = ( e ? [cutCell(Q, ax2, c2, Wd - 1, !aHi), cutCell(Q, ax2, c2, Wd - 2, !aHi)]
                     : [cutCell(Q, ax2, c2, 0, !aHi), cutCell(Q, ax2, c2, 1, !aHi)] );
        // The junction must be at a corner of Bs other than bp's corner.
        if (cornerOf(Bs, jc[0]) === cornerOf(Bs, bp)) { continue; }
        var na = jc.map(function (g) { var d = ( aHi ? 1 : -1 ); return ( ax2 ? [g[0], g[1] + d] : [g[0] + d, g[1]] ); });
        if ( na.some(function (z) { return ( same(z, s) || same(z, t) ); }) ) { continue; }
        // The new port must be at a corner of A other than kp's corner.
        if (cornerOf(A, na[0]) === cornerOf(A, kp)) { continue; }
        out.push({ kind: "peel", ax: ax2, c: c2, A: A, Bs: Bs, bp: bp, kp: kp, jc: jc, na: na });
      }
    }
  }
  return out;
}

var wmemo = new Map();
function Wq(Q, s, t, p, q) { return W(Q, s, t, p, q, true); }
function W(Q, s, t, p, q, quiet) {
  var e = invW(Q, s, t, p, q);
  if (e !== null) { return fail("W invariant: " + e, { Q: Q, s: s, t: t, p: p, q: q }); }
  if (LZ(Q)) {
    var ok = ( twoFeasible(Q, s, p, q, t) || twoFeasible(Q, s, q, p, t) );
    if ( !ok && !quiet ) { fail("W leaf infeasible", { Q: Q, s: s, t: t, p: p, q: q }); }
    st( ok ? "W leaf" : "W leaf bad" );
    return ok;
  }
  var key = [Q.w, Q.h, (Q.x0 + Q.y0) & 1].concat([s, t, p, q].map(function (z) { return (z[0] - Q.x0) + "_" + (z[1] - Q.y0); })).join(",") + ( quiet ? "q" : "" );
  if (wmemo.has(key)) { return wmemo.get(key); }
  wmemo.set(key, true);
  if (process.env.BT) {
    var plans = wPlans(Q, s, t, p, q), rb = false;
    for (var pi2 = 0; (pi2 < plans.length) && !rb; pi2++) { rb = wRunPlan(Q, s, t, p, q, plans[pi2], true); }
    if ( !rb && !quiet ) { fail("W no plan (bt) " + Math.max(Q.w, Q.h) + "x" + Math.min(Q.w, Q.h), { Q: Q, s: s, t: t, p: p, q: q }); }
    wmemo.set(key, rb);
    return rb;
  }
  var P = wPlan(Q, s, t, p, q), r;
  if (P === null) {
    r = ( quiet ? false : fail("W no plan " + Math.max(Q.w, Q.h) + "x" + Math.min(Q.w, Q.h), { Q: Q, s: s, t: t, p: p, q: q }) );
    if (quiet) { st("W no plan (quiet)"); }
    wmemo.set(key, r);
    return r;
  }
  if (P.kind === "sep") {
    st("W sep");
    var sp = ( (sideOf(Q, P.ax, P.c, p) === P.ss) ? p : q ), tp = ( same(sp, p) ? q : p );
    var S0 = P.P[P.ss], S1 = P.P[P.ts];
    if ( !compat(S0, sp, s) || !compat(S1, tp, t) ) { r = false; if (!quiet) { fail("W sep colour", { Q: Q, s: s, t: t, p: p, q: q }); } }
    else { r = ( SZ.S(S0, sp, s) && SZ.S(S1, tp, t) ); }
    wmemo.set(key, r);
    return r;
  }
  st("W peel");
  var Bs = P.Bs, b2 = ( even(Bs) ? (1 - col(P.bp)) : col(P.bp) );
  var j = ( (col(P.jc[0]) === b2) ? P.jc[0] : P.jc[1] ), ji = ( same(j, P.jc[0]) ? 0 : 1 ), np = P.na[ji];
  if (invC(Bs, P.bp, j) !== null) { r = false; if (!quiet) { fail("W peel C: " + invC(Bs, P.bp, j), { Q: Q, s: s, t: t, p: p, q: q }); } }
  else { r = W(P.A, s, t, np, P.kp, quiet); }
  wmemo.set(key, r);
  return r;
}

function wRunPlan(Q, s, t, p, q, P, quiet) {
  if (P.kind === "sep") {
    var sp = ( (sideOf(Q, P.ax, P.c, p) === P.ss) ? p : q ), tp = ( same(sp, p) ? q : p );
    var S0 = P.P[P.ss], S1 = P.P[P.ts];
    if ( !compat(S0, sp, s) || !compat(S1, tp, t) ) { return false; }
    return ( SZ.S(S0, sp, s) && SZ.S(S1, tp, t) );
  }
  var Bs = P.Bs, b2 = ( even(Bs) ? (1 - col(P.bp)) : col(P.bp) );
  var j = ( (col(P.jc[0]) === b2) ? P.jc[0] : P.jc[1] ), ji = ( same(j, P.jc[0]) ? 0 : 1 ), np = P.na[ji];
  if (invC(Bs, P.bp, j) !== null) { return false; }
  return W(P.A, s, t, np, P.kp, quiet);
}

//----------------------------------------------------------------------------
// Enumeration
//----------------------------------------------------------------------------

var t0 = Date.now(), cnt = 0;
var ONLY = ( process.env.SHAPES ? process.env.SHAPES.split(";").map(function (z) { return z.split("x").map(Number); }) : null );
for (var w = 4; w <= N; w++) {
  for (var h = 4; h <= N; h++) {
    if ( (w > 3 * h) || (h > 3 * w) ) { continue; }
    if ( ONLY && !ONLY.some(function (z) { return ( (z[0] === w) && (z[1] === h) ); }) ) { continue; }
    for (var par = 0; par < 2; par++) {
      var B = { x0: par, y0: 0, w: w, h: h }, n = w * h, cells = [];
      for (var i = 0; i < n; i++) { cells.push([par + (i % w), Math.floor(i / w)]); }
      if (MODE === "W") {
        // Every geometric W state: ports at two different corners, each on a
        // chosen side (dir 0: along x, 1: along y) at offset 0 or 1 by colour;
        // ends off the four candidate cells. Passes if some colour pair works.
        var corners = [[0, 0], [1, 0], [0, 1], [1, 1]];
        var cand = function (k, dir) {
          var x = ( k[0] ? (B.x0 + w - 1) : B.x0 ), y = ( k[1] ? (B.y0 + h - 1) : B.y0 );
          var dx = ( k[0] ? -1 : 1 ), dy = ( k[1] ? -1 : 1 );
          return ( dir ? [[x, y], [x, y + dy]] : [[x, y], [x + dx, y]] );
        };
        for (var kp = 0; kp < 4; kp++) { for (var kq = kp + 1; kq < 4; kq++) {
          for (var dp = 0; dp < 2; dp++) { for (var dq = 0; dq < 2; dq++) {
            var cp = cand(corners[kp], dp), cq = cand(corners[kq], dq), allc = cp.concat(cq);
            for (var j1 = 0; j1 < n; j1++) { for (var j2 = j1 + 1; j2 < n; j2++) {
              var s1 = cells[j1], t1 = cells[j2];
              if ( allc.some(function (z) { return ( same(z, s1) || same(z, t1) ); }) ) { continue; }
              cnt++;
              var okw = false;
              for (var ca = 0; (ca < 2) && !okw; ca++) { for (var cb = 0; (cb < 2) && !okw; cb++) {
                var pp = ( (col(cp[0]) === ca) ? cp[0] : cp[1] ), qq = ( (col(cq[0]) === cb) ? cq[0] : cq[1] );
                if (Wq(B, s1, t1, pp, qq)) { okw = true; }
              } }
              if (!okw) { fail("W all-states: no colouring " + Math.max(w, h) + "x" + Math.min(w, h), { B: B, s: s1, t: t1, cp: cp, cq: cq }); }
            } }
          } }
        } }
      }
      if (MODE === "T") {
        for (var i1 = 0; i1 < n; i1++) {
          for (var i2 = i1 + 1; i2 < n; i2++) {
            if (invT(B, cells[i1], cells[i2]) !== null) { continue; }
            cnt++;
            T(B, cells[i1], cells[i2]);
          }
        }
      }
    }
  }
}
var fl = {};
SZ.fails.forEach(function (v, k) { fl[k] = v; });
if (process.env.ALLFAIL) { fl.__all = ALLF; }
console.log(JSON.stringify({ N: N, mode: MODE, count: cnt, stats: SZ.stats, fails: fl, secs: (Date.now() - t0) / 1000 }, null, 1));
