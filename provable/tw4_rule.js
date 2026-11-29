// SPDX-License-Identifier: CC0-1.0
//
// tw4_rule.js
//
// Both ends interior. Two-path jobs W carry their ports as descriptors
// (corner k, side d): the port is the corner cell or the next cell along the
// side, chosen by the port's colour. Layouts (up to symmetry):
//
//   O  opposite corners, different sides;
//   P  opposite corners, parallel sides;
//   S  adjacent corners, both on the side they share.
//
// Rules (first geometrically valid candidate in a fixed order; validity uses
// the box, the ends, their colours and the port descriptors, never the
// port colours):
//
//   sep    cut with one end and one port on each side: S on each side;
//   zoom   quadrant at a corner with both ends; the rest split into two
//          boxes with one port each: C in each, new ports O in the quadrant;
//   peel   cut with both ends on one side, one port on the other: C there;
//   lift   cut with both ends on one side, both ports on the other, which a
//          perpendicular cut splits one port per part: two C, S above.
//
// Every child W must be even, not trapped, layout O, P or S, with the ends
// off its port candidates. T: sep (two S), zoom (-> O), uturn (-> S).
//
// usage: MODE=T|O|P|S node tw4_rule.js MAXSIDE   (SHAPES="WxH;...")
//
"use strict";

var SZ = require("./sz_rule.js");
var col = SZ.col, same = SZ.same, inB = SZ.inB, shapeOK = SZ.shapeOK, even = SZ.even, compat = SZ.compat,
    cuts = SZ.cuts, nearMid = SZ.nearMid, invC = SZ.invC, LS = SZ.LS, LZ = SZ.LZ,
    twoFeasible = SZ.twoFeasible, st = SZ.st, fail = SZ.fail;

var N = Number(process.argv[2] || 10), MODE = process.env.MODE || "T";
var ONLY = ( process.env.SHAPES ? process.env.SHAPES.split(";").map(function (z) { return z.split("x").map(Number); }) : null );
var TRACE = !!process.env.TRACE;
function tr(m) { if (TRACE) { console.error(m); } }

// MIDSALL: every cut position (small boxes with SMALLALL), else the middle third.
var MIDSALL = false;
function mids(L) { return ( MIDSALL ? cuts(L) : cuts(L).filter(function (c) { return nearMid(c, L); }) ); }
function isSmall(Q) { return ( Math.min(Q.w, Q.h) <= Number(process.env.SMALLB || 9) ); }

// Corner k of B: bit 0 right, bit 1 top.
function cornerCell(B, k) { return [ ( (k & 1) ? (B.x0 + B.w - 1) : B.x0 ), ( (k & 2) ? (B.y0 + B.h - 1) : B.y0 ) ]; }
// Candidate cells of a port descriptor {k, d} (d 0: along x, 1: along y).
function cands(B, D) {
  var c = cornerCell(B, D.k);
  if (D.d === 0) { return [c, [c[0] + ( (D.k & 1) ? -1 : 1 ), c[1]]]; }
  return [c, [c[0], c[1] + ( (D.k & 2) ? -1 : 1 )]];
}
function cellOf(B, D, cl) { var cs = cands(B, D); return ( (col(cs[0]) === cl) ? cs[0] : cs[1] ); }

function layout(A, Bd) {
  var x = A.k ^ Bd.k;
  if (x === 3) { return ( (A.d !== Bd.d) ? "O" : "P" ); }
  if (x === 1) { return ( ((A.d === 0) && (Bd.d === 0)) ? "S" : null ); }
  if (x === 2) { return ( ((A.d === 1) && (Bd.d === 1)) ? "S" : null ); }
  return null;
}

// Port traps: corner cells (none of s, t, the ports) whose two neighbours
// are an end and a port. Such a corner forces the path end - corner - port.
// Two traps with different ends and different ports leave 6 cells in all:
// infeasible on boxes larger than that (dtrap).
function adj(p, q) { return ( Math.abs(p[0] - q[0]) + Math.abs(p[1] - q[1]) === 1 ); }
function portTraps(Q, s, t, pA, pB) {
  var out = [];
  for (var k = 0; k < 4; k++) {
    var c = cornerCell(Q, k);
    if ( [s, t, pA, pB].some(function (z) { return same(z, c); }) ) { continue; }
    [s, t].forEach(function (e, ie) { [pA, pB].forEach(function (p, ip) {
      if ( adj(e, c) && adj(p, c) ) { out.push([ie, ip]); }
    }); });
  }
  return out;
}
function dtrap(Q, s, t, A, Bd, ca, cb) {
  var tr2 = portTraps(Q, s, t, cellOf(Q, A, ca), cellOf(Q, Bd, cb));
  for (var i = 0; i < tr2.length; i++) { for (var j = 0; j < tr2.length; j++) {
    if ( (tr2[i][0] !== tr2[j][0]) && (tr2[i][1] !== tr2[j][1]) ) { return true; }
  } }
  return false;
}
function trapped(Q, s, t) {
  for (var k = 0; k < 4; k++) {
    var c = cornerCell(Q, k);
    if ( (Math.abs(s[0] - c[0]) + Math.abs(s[1] - c[1]) === 1) && (Math.abs(t[0] - c[0]) + Math.abs(t[1] - c[1]) === 1) ) { return true; }
  }
  return false;
}

// Parts of B for a cut of axis ax (0: vertical cut x = x0 + c, 1: horizontal).
function parts(B, ax, c) {
  return ( ax ? [{ x0: B.x0, y0: B.y0, w: B.w, h: c }, { x0: B.x0, y0: B.y0 + c, w: B.w, h: B.h - c }]
              : [{ x0: B.x0, y0: B.y0, w: c, h: B.h }, { x0: B.x0 + c, y0: B.y0, w: B.w - c, h: B.h }] );
}
function sideOfCell(B, ax, c, p) { return ( ((ax ? (p[1] - B.y0) : (p[0] - B.x0)) < c) ? 0 : 1 ); }
// Corner k of B as a corner of the part: the part of B that contains it.
function cornerIn(Pt, cell) {
  for (var k = 0; k < 4; k++) { if (same(cornerCell(Pt, k), cell)) { return k; } }
  return -1;
}

// A child W is acceptable if even, layout O/P/S, ends off candidates, not
// trapped.
// Standard descriptors of the layouts (frame at corner 0, no swap).
var STD = { O: [{ k: 1, d: 1 }, { k: 2, d: 0 }], P: [{ k: 1, d: 1 }, { k: 2, d: 1 }], S: [{ k: 0, d: 0 }, { k: 1, d: 0 }] };

// The frames in which (A, Bd) is the standard pair of its layout: list of
// {U, V, s, t} with the ends in frame coordinates.
function stdFrames(Q, s, t, A, Bd) {
  var L = layout(A, Bd), out = [];
  if (L === null) { return out; }
  var ca = cands(Q, A), cb = cands(Q, Bd);
  for (var k = 0; k < 4; k++) { for (var sw = 0; sw < 2; sw++) {
    var F = SZ.frame(Q, k, sw === 1), O0 = { x0: 0, y0: 0, w: F.U, h: F.V };
    var s0 = cands(O0, STD[L][0]), s1 = cands(O0, STD[L][1]);
    var fa = ca.map(F.fr), fb = cb.map(F.fr);
    var eqL = function (x, y) { return ( same(x[0], y[0]) && same(x[1], y[1]) ); };
    if ( (eqL(fa, s0) && eqL(fb, s1)) || (eqL(fa, s1) && eqL(fb, s0)) ) {
      out.push({ L: L, U: F.U, V: F.V, s: F.fr(s), t: F.fr(t) });
    }
  } }
  return out;
}
var FILTF = ( process.env.FILT ? new Function("L", "U", "V", "su", "sv", "tu", "tv", "return (" + process.env.FILT + ");") : null );
function filtOK(Q, s, t, A, Bd) {
  if (FILTF === null) { return true; }
  var fs = stdFrames(Q, s, t, A, Bd);
  if (fs.length === 0) { return false; }
  var chk = function (f) { return FILTF(f.L, f.U, f.V, f.s[0], f.s[1], f.t[0], f.t[1]); };
  return ( process.env.FILTANY ? fs.some(chk) : fs.every(chk) );
}

function childOK(Q, s, t, A, Bd) {
  if ( !shapeOK(Q) || !even(Q) || (layout(A, Bd) === null) ) { return false; }
  if ( !inB(Q, s) || !inB(Q, t) ) { return false; }
  var cs = cands(Q, A).concat(cands(Q, Bd));
  if ( cs.some(function (z) { return ( same(z, s) || same(z, t) ); }) ) { return false; }
  if (trapped(Q, s, t)) { return false; }
  // infeasible small states (no colouring has a cover) are outside the invariant
  if ( (INFT.size > 0) && stdFrames(Q, s, t, A, Bd).some(function (f) { return INFT.has(excKey(f.L, f.U, f.V, f.s, f.t)); }) ) { return false; }
  if ( process.env.NOS && (layout(A, Bd) === "S") && ( (CHILDCTX === "O") || (CHILDCTX === "P") ) ) { return false; }
  if ( process.env.SEPS && (layout(A, Bd) === "S") ) {
    var pl = wPlan(Q, s, t, A, Bd);
    if ( (pl === null) || (pl.kind !== "sep") ) { return false; }
  }
  return filtOK(Q, s, t, A, Bd);
}

//----------------------------------------------------------------------------
// W
//----------------------------------------------------------------------------

var wmemo = new Map(), SPROF = new Map();
// SMALLDUMP: small W states (short side <= SMALLB) called directly from a
// large W or a T job, with their result.
var CALLER = null, REACHSMALL = new Map();
// EXCTAB: small exception states (LISTEXC lines of a SOMECOL run), keyed by
// layout, frame sides and the unordered ends in frame coordinates.
var EXCT = null, INFT = new Set();
function excKey(L, U, V, a, b) {
  var e = [a, b].sort(function (x, y) { return ( (x[0] - y[0]) || (x[1] - y[1]) ); });
  return [L, U, V, e[0][0], e[0][1], e[1][0], e[1][1]].join(",");
}
if (process.env.EXCTAB) {
  EXCT = new Set();
  require("fs").readFileSync(process.env.EXCTAB, "utf8").split("\n").forEach(function (ln) {
    if (!ln.trim()) { return; }
    var d = JSON.parse(ln);
    if (d.feasible) { EXCT.add(excKey(d.L, d.w, d.h, d.s, d.t)); }
    else { INFT.add(excKey(d.L, d.w, d.h, d.s, d.t)); }
  });
}
function excHit(Q, s, t, A, Bd) {
  return stdFrames(Q, s, t, A, Bd).some(function (f) { return EXCT.has(excKey(f.L, f.U, f.V, f.s, f.t)); });
}
// CANON: every W job is first moved to its canonical frame (box at the
// origin, descriptors the standard pair of the layout, the first frame in
// the order k = 0..3, sw = 0..1), as in the Lean construction.
function eqL(x, y) { return ( same(x[0], y[0]) && same(x[1], y[1]) ); }
function canonW(Q, s, t, A, Bd, ca, cb) {
  var L = layout(A, Bd);
  if (L === null) { return null; }
  var pA = cellOf(Q, A, ca), pB = cellOf(Q, Bd, cb), cA = cands(Q, A), cB = cands(Q, Bd);
  for (var k = 0; k < 4; k++) { for (var sw = 0; sw < 2; sw++) {
    var F = SZ.frame(Q, k, sw === 1), O0 = { x0: 0, y0: 0, w: F.U, h: F.V };
    var s0 = cands(O0, STD[L][0]), s1 = cands(O0, STD[L][1]), fa = cA.map(F.fr), fb = cB.map(F.fr);
    if ( eqL(fa, s0) && eqL(fb, s1) ) { return [O0, F.fr(s), F.fr(t), STD[L][0], STD[L][1], col(F.fr(pA)), col(F.fr(pB))]; }
    if ( eqL(fa, s1) && eqL(fb, s0) ) { return [O0, F.fr(s), F.fr(t), STD[L][0], STD[L][1], col(F.fr(pB)), col(F.fr(pA))]; }
  } }
  return null;
}
function W(Q, s, t, A, Bd, ca, cb) {
  if (process.env.CANON) {
    var cw = canonW(Q, s, t, A, Bd, ca, cb);
    if (cw === null) { st("W canon none"); return false; }
    var isId = ( (Q.x0 === 0) && (Q.y0 === 0) && (A.k === cw[3].k) && (A.d === cw[3].d) && (Bd.k === cw[4].k) && (Bd.d === cw[4].d) &&
                 same(s, cw[1]) && same(t, cw[2]) && (ca === cw[5]) && (cb === cw[6]) );
    if (!isId) { return W(cw[0], cw[1], cw[2], cw[3], cw[4], cw[5], cw[6]); }
  }
  var rec = ( process.env.SMALLDUMP && isSmall(Q) && (CALLER !== null) && !isSmall(CALLER) );
  var sv = CALLER;
  CALLER = Q;
  var r = W0(Q, s, t, A, Bd, ca, cb);
  CALLER = sv;
  if (rec) {
    // frame-free key: box sides, parity, ends and descriptors relative to the box
    var k = [Q.w, Q.h, (Q.x0 + Q.y0) & 1, s[0] - Q.x0, s[1] - Q.y0, t[0] - Q.x0, t[1] - Q.y0, A.k, A.d, Bd.k, Bd.d, ca, cb].join(",");
    REACHSMALL.set(k, r);
  }
  return r;
}
// W job: ports given by descriptors A, Bd and colours ca, cb.
function W0(Q, s, t, A, Bd, ca, cb) {
  var pA = cellOf(Q, A, ca), pB = cellOf(Q, Bd, cb);
  if ( process.env.SPROFILE && (layout(A, Bd) === "S") ) {
    // port side: the side shared by the two corners; distance of the ends from it, and the box side lengths.
    var ky = ( ((A.k ^ Bd.k) === 1) ? 1 : 0 ), along = ( ky ? Q.w : Q.h ), across = ( ky ? Q.h : Q.w );
    var dist = function (z) {
      if (ky) { return ( (A.k & 2) ? (Q.y0 + Q.h - 1 - z[1]) : (z[1] - Q.y0) ); }
      return ( (A.k & 1) ? (Q.x0 + Q.w - 1 - z[0]) : (z[0] - Q.x0) );
    };
    var d = Math.min(dist(s), dist(t)), keyp = [along, across].join("x");
    var cur = SPROF.get(keyp);
    if ( (cur === undefined) || (d < cur) ) { SPROF.set(keyp, d); }
  }
  tr("W " + JSON.stringify([Q, s, t, A, Bd, pA, pB]));
  if ( process.env.ORACLE && (Math.min(Q.w, Q.h) <= Number(process.env.ORACLE)) ) {
    var okO = ( twoFeasible(Q, s, pA, pB, t) || twoFeasible(Q, s, pB, pA, t) );
    st( okO ? "W oracle ok" : "W oracle infeasible" );
    return okO;
  }
  if (LZ(Q)) {
    var ok = ( twoFeasible(Q, s, pA, pB, t) || twoFeasible(Q, s, pB, pA, t) );
    st( ok ? ("W leaf " + layout(A, Bd)) : ("W leaf bad " + layout(A, Bd)) );
    return ok;
  }
  var key = [Q.w, Q.h, (Q.x0 + Q.y0) & 1, s[0] - Q.x0, s[1] - Q.y0, t[0] - Q.x0, t[1] - Q.y0, A.k, A.d, Bd.k, Bd.d, ca, cb].join(",");
  if (wmemo.has(key)) { return wmemo.get(key); }
  wmemo.set(key, false);
  var r;
  if ( process.env.SMALLBT && isSmall(Q) ) {
    // all accepted plans in order, first one whose run succeeds
    var all = [];
    COLLECT = all; wPlan(Q, s, t, A, Bd, [ca, cb]); COLLECT = null;
    r = false;
    for (var ip = 0; (ip < all.length) && !r; ip++) { r = wRun(Q, s, t, A, Bd, ca, cb, all[ip]); }
    st( r ? "W small bt ok" : ( all.length ? "W small bt fail" : "W small no plan" ) );
  }
  else {
    var P = wPlan(Q, s, t, A, Bd, [ca, cb]);
    if ( process.env.SYMCHK && (P !== null) && (P.kind !== "sep") && (ca !== cb) ) {
      // local checks for this colouring and the other admissible one
      var l1 = localOK(Q, s, t, A, Bd, ca, cb, P), l2 = localOK(Q, s, t, A, Bd, 1 - ca, 1 - cb, P);
      st( (l1 === l2) ? ("sym " + P.kind) : ("ASYM " + P.kind) );
      if (l1 !== l2) { fail("asym " + P.kind, { Q: Q, s: s, t: t, A: A, Bd: Bd, ca: ca, cb: cb }); }
    }
    if (P === null) { st("W no plan"); r = false; tr("no plan"); }
    else { st("W " + P.kind); r = wRun(Q, s, t, A, Bd, ca, cb, P); tr(P.kind + " -> " + r); }
  }
  if ( !r && EXCT && isSmall(Q) && excHit(Q, s, t, A, Bd) ) {
    // exception table: solved for every feasible colouring
    r = ( twoFeasible(Q, s, pA, pB, t) || twoFeasible(Q, s, pB, pA, t) );
    st( r ? "W exc table" : "W exc table infeasible colouring" );
  }
  wmemo.set(key, r);
  if ( r && process.env.SDUMP && (layout(A, Bd) === "S") ) {
    var kyx = ( ((A.k ^ Bd.k) === 1) ? 1 : 0 );
    var dd = function (z) {
      if (kyx) { return ( (A.k & 2) ? (Q.y0 + Q.h - 1 - z[1]) : (z[1] - Q.y0) ); }
      return ( (A.k & 1) ? (Q.x0 + Q.w - 1 - z[0]) : (z[0] - Q.x0) );
    };
    // position along the port side (distance from the port-A end)
    var aa = function (z) {
      if (kyx) { return ( (A.k & 1) ? (Q.x0 + Q.w - 1 - z[0]) : (z[0] - Q.x0) ); }
      return ( (A.k & 2) ? (Q.y0 + Q.h - 1 - z[1]) : (z[1] - Q.y0) );
    };
    SDUMPSET.add([( kyx ? Q.w : Q.h ), ( kyx ? Q.h : Q.w ), dd(s), dd(t), aa(s), aa(t)].join(","));
  }
  if ( r && process.env.REACHDUMP ) {
    stdFrames(Q, s, t, A, Bd).forEach(function (f) {
      var e = [f.s, f.t].sort(function (x, y) { return ( (x[0] - y[0]) || (x[1] - y[1]) ); });
      REACH.add([f.L, f.U, f.V, e[0][0], e[0][1], e[1][0], e[1][1], ca, cb].join(","));
    });
  }
  return r;
}
var REACH = new Set(), SDUMPSET = new Set(), NPD = [];

var CHILDCTX = null;
// CURCOL: port colours of the job whose plan is being chosen (PLANCOL), or
// null. With PLANCOL a plan is taken only if its local colour checks pass.
var CURCOL = null;
function wPlan(Q, s, t, A, Bd, cc) {
  var save = CHILDCTX, saveC = CURCOL;
  CHILDCTX = layout(A, Bd); CURCOL = ( (process.env.PLANCOL && cc) ? cc : null );
  var r = wPlan0(Q, s, t, A, Bd);
  CHILDCTX = save; CURCOL = saveC;
  return r;
}
// COLLECT: when set to an array, every accepted plan is pushed to it and the
// search goes on (backtracking on small boxes).
var COLLECT = null;
function wPlan0(Q, s, t, A, Bd) {
  var cc0 = CURCOL, col0 = COLLECT, mid0 = MIDSALL;
  CURCOL = null; COLLECT = null; MIDSALL = ( !!process.env.SMALLALL && isSmall(Q) );
  var acc = function (P) {
    if ( (cc0 !== null) && !localOK(Q, s, t, A, Bd, cc0[0], cc0[1], P) ) { return false; }
    if (col0 !== null) { col0.push(P); return false; }
    MIDSALL = mid0;
    return true;
  };
  var r = wPlan1(Q, s, t, A, Bd, acc);
  MIDSALL = mid0;
  return r;
}
function wPlan1(Q, s, t, A, Bd, acc) {
  var cA = cornerCell(Q, A.k), cB = cornerCell(Q, Bd.k), ax, i, c, Pt, e;
  var lens = [Q.w, Q.h];
  // sep
  for (ax = 0; ax < 2; ax++) {
    var cs = mids(lens[ax]);
    for (i = 0; i < cs.length; i++) {
      c = cs[i]; Pt = parts(Q, ax, c);
      if ( !shapeOK(Pt[0]) || !shapeOK(Pt[1]) ) { continue; }
      var ss = sideOfCell(Q, ax, c, s), ts = sideOfCell(Q, ax, c, t), as = sideOfCell(Q, ax, c, cA), bs = sideOfCell(Q, ax, c, cB);
      if ( (ss === ts) || (as === bs) ) { continue; }
      var es = [[Pt[ss], s], [Pt[ts], t]];
      if ( !es.every(function (z) { return ( even(z[0]) || (col(z[1]) === ((z[0].x0 + z[0].y0) & 1)) ); }) ) { continue; }
      // Same-colour ends: both ports have the other colour, so odd parts
      // cannot be coloured.
      if ( process.env.CLASSSEP && (col(s) === col(t)) && (!even(Pt[0]) || !even(Pt[1])) ) { continue; }
      var P0 = { kind: "sep", ax: ax, c: c, Pt: Pt }; if (acc(P0)) { return P0; }
    }
  }
  // zoom: corner K, quadrant c x r measured from K, split 0/1.
  for (var K = 0; K < ( process.env.NOWZOOM ? 0 : 4 ); K++) {
    var cu = mids(Q.w), cv = mids(Q.h);
    for (i = 0; i < cu.length; i++) { for (var j = 0; j < cv.length; j++) { for (var sp = 0; sp < 2; sp++) {
      var z = zoomGeo(Q, K, cu[i], cv[j], sp);
      if (z === null) { continue; }
      if ( !inB(z.Qd, s) || !inB(z.Qd, t) ) { continue; }
      // one port in each outer box, at a corner other than the junction's
      var inR1A = inB(z.R1, cA), inR1B = inB(z.R1, cB), inR2A = inB(z.R2, cA), inR2B = inB(z.R2, cB);
      if ( !( (inR1A && inR2B) || (inR1B && inR2A) ) ) { continue; }
      var x1 = ( inR1A ? A : Bd ), x2 = ( inR1A ? Bd : A );
      if ( (cornerIn(z.R1, cornerCell(Q, x1.k)) === z.j1k) || (cornerIn(z.R2, cornerCell(Q, x2.k)) === z.j2k) ) { continue; }
      // ODDZ: both outer boxes odd flips both port colours of the quadrant.
      var parOK = ( (even(z.R1) && even(z.R2)) || ( !!process.env.ODDZ && !even(z.R1) && !even(z.R2) ) );
      if ( !parOK || !even(z.Qd) ) { continue; }
      if (!childOK(z.Qd, s, t, z.n1, z.n2)) { continue; }
      var P0 = { kind: "zoom", z: z, x1: x1, x2: x2 }; if (acc(P0)) { return P0; }
    } } }
  }
  // zoomP: quadrant at the corner of one port X with both ends; the rest is
  // R_Y (with the other port Y) and R_0 (no port), chained Y -> R_Y -> R_0
  // -> new port of the quadrant.
  if (process.env.ZOOMP) {
    for (var KP = 0; KP < 2; KP++) {
      var Xp = ( KP ? Bd : A ), Yp = ( KP ? A : Bd ), K2 = Xp.k;
      var cu2 = mids(Q.w), cv2 = mids(Q.h);
      for (i = 0; i < cu2.length; i++) { for (var j2 = 0; j2 < cv2.length; j2++) { for (var sp2 = 0; sp2 < 2; sp2++) {
        var z2 = zoomGeo(Q, K2, cu2[i], cv2[j2], sp2);
        if (z2 === null) { continue; }
        if ( !inB(z2.Qd, s) || !inB(z2.Qd, t) ) { continue; }
        var cY = cornerCell(Q, Yp.k), yIn1 = inB(z2.R1, cY), yIn2 = inB(z2.R2, cY);
        if (yIn1 === yIn2) { continue; }
        if ( !even(z2.R1) || !even(z2.R2) || !even(z2.Qd) ) { continue; }
        // R_0 is the box without Y; its exit is the quadrant side it touches.
        var RY = ( yIn1 ? z2.R1 : z2.R2 ), R0 = ( yIn1 ? z2.R2 : z2.R1 ), nNew = ( yIn1 ? z2.n2 : z2.n1 );
        var kX = { k: cornerIn(z2.Qd, cornerCell(Q, Xp.k)), d: Xp.d };
        if (kX.k < 0) { continue; }
        if (!childOK(z2.Qd, s, t, kX, nNew)) { continue; }
        var mc = meetCells({ R1: RY, R2: R0 });
        if (mc === null) { continue; }
        var P0 = { kind: "zoomP", z: z2, X: Xp, Y: Yp, RY: RY, R0: R0, nNew: nNew, kX: kX, mc: mc }; if (acc(P0)) { return P0; }
      } } }
    }
  }
  // peel (cuts ordered so that the ends' part is as large as possible)
  for (ax = 0; ax < 2; ax++) {
    var cs2 = mids(lens[ax]).slice();
    if (process.env.BIGCHILD) {
      var sSide = function (cc) { return sideOfCell(Q, ax, cc, s); };
      cs2.sort(function (x, y) {
        var ax2 = ( (sSide(x) === 0) ? x : (lens[ax] - x) ), ay2 = ( (sSide(y) === 0) ? y : (lens[ax] - y) );
        return ay2 - ax2;
      });
    }
    for (i = 0; i < cs2.length; i++) {
      c = cs2[i]; Pt = parts(Q, ax, c);
      if ( !shapeOK(Pt[0]) || !shapeOK(Pt[1]) || !even(Pt[0]) || !even(Pt[1]) ) { continue; }
      var sa = sideOfCell(Q, ax, c, s);
      if (sa !== sideOfCell(Q, ax, c, t)) { continue; }
      var aS = sideOfCell(Q, ax, c, cA), bS = sideOfCell(Q, ax, c, cB);
      if ( ((aS !== sa) ? 1 : 0) + ((bS !== sa) ? 1 : 0) !== 1 ) { continue; }
      var X = ( (aS !== sa) ? A : Bd ), Y = ( (aS !== sa) ? Bd : A ), Bs = Pt[1 - sa], Ac = Pt[sa];
      for (e = 0; e < 2; e++) {
        var pg = peelGeo(Q, ax, c, sa, e);
        if (cornerIn(Bs, cornerCell(Q, X.k)) === pg.jk) { continue; }
        if (!childOK(Ac, s, t, Y, pg.nd)) { continue; }
        var P0 = { kind: "peel", ax: ax, c: c, Bs: Bs, Ac: Ac, X: X, Y: Y, pg: pg, sa: sa }; if (acc(P0)) { return P0; }
      }
    }
  }
  // lift
  for (ax = 0; ax < 2; ax++) {
    var cs3 = mids(lens[ax]), oth = mids(lens[1 - ax]);
    for (i = 0; i < cs3.length; i++) {
      c = cs3[i]; Pt = parts(Q, ax, c);
      if ( !shapeOK(Pt[0]) || !shapeOK(Pt[1]) ) { continue; }
      var sb = sideOfCell(Q, ax, c, s);
      if (sb !== sideOfCell(Q, ax, c, t)) { continue; }
      if ( (sideOfCell(Q, ax, c, cA) === sb) || (sideOfCell(Q, ax, c, cB) === sb) ) { continue; }
      var Bs2 = Pt[1 - sb], Ac2 = Pt[sb];
      for (var m = 0; m < oth.length; m++) {
        var c2 = oth[m], Pb = parts(Bs2, 1 - ax, c2);
        var parOK2 = ( (even(Pb[0]) && even(Pb[1])) || ( !!process.env.ODDZ && !even(Pb[0]) && !even(Pb[1]) ) );
        if ( !shapeOK(Pb[0]) || !shapeOK(Pb[1]) || !parOK2 || !even(Ac2) ) { continue; }
        var a0 = inB(Pb[0], cA), b0 = inB(Pb[0], cB);
        if (a0 === b0) { continue; }
        var X0 = ( a0 ? A : Bd ), X1 = ( a0 ? Bd : A );
        var lg = liftGeo(Q, ax, c, sb, Pb);
        if ( (cornerIn(Pb[0], cornerCell(Q, X0.k)) === lg.j0k) || (cornerIn(Pb[1], cornerCell(Q, X1.k)) === lg.j1k) ) { continue; }
        if (!childOK(Ac2, s, t, lg.n0, lg.n1)) { continue; }
        var P0 = { kind: "lift", ax: ax, c: c, Pb: Pb, Ac: Ac2, X0: X0, X1: X1, lg: lg }; if (acc(P0)) { return P0; }
      }
    }
  }
  return null;
}

// Geometry of a zoom toward corner K of Q: quadrant Qd, outer boxes R1, R2,
// junction corners j1k (of R1), j2k (of R2), new port descriptors n1, n2 of
// Qd (n1 next to R1, n2 next to R2), and junction cells adjacent to them.
function zoomGeo(Q, K, c, r, sp) {
  var fx = (K & 1), fy = (K & 2) ? 1 : 0, U = Q.w, V = Q.h;
  // Work in the frame with K at the origin, then map back.
  function box(u0, u1, v0, v1) {
    var x0 = ( fx ? (Q.x0 + U - u1) : (Q.x0 + u0) ), y0 = ( fy ? (Q.y0 + V - v1) : (Q.y0 + v0) );
    return { x0: x0, y0: y0, w: u1 - u0, h: v1 - v0 };
  }
  function kOf(bx, by) { return ( (bx ? 1 : 0) | (by ? 2 : 0) ); }
  function kk(rx, ry) { return kOf( fx ? !rx : rx, fy ? !ry : ry ); }
  var Qd = box(0, c, 0, r), R1, R2, j1k, j2k, n1, n2;
  if (sp === 0) {
    R1 = box(c, U, 0, V); R2 = box(0, c, r, V);
    j1k = kk(false, false); n1 = { k: kk(true, false), d: 1 };
    j2k = kk(false, false); n2 = { k: kk(false, true), d: 0 };
  } else {
    R1 = box(0, U, r, V); R2 = box(c, U, 0, r);
    j1k = kk(false, false); n1 = { k: kk(false, true), d: 0 };
    j2k = kk(false, false); n2 = { k: kk(true, false), d: 1 };
  }
  if ( !shapeOK(Qd) || !shapeOK(R1) || !shapeOK(R2) ) { return null; }
  return { Qd: Qd, R1: R1, R2: R2, j1k: j1k, j2k: j2k, n1: n1, n2: n2, sp: sp, K: K };
}

// Geometry of a peel: the junction corner jk of the far part (at end e of
// the cut line) and the new port descriptor nd of the ends' part.
function peelGeo(Q, ax, c, sa, e) {
  // far part side 1 - sa; the cut line runs along axis 1 - ax.
  var Pt = parts(Q, ax, c), Bs = Pt[1 - sa], Ac = Pt[sa];
  var jk, nk;
  if (ax === 0) {
    // vertical cut; far part left (sa = 1) or right (sa = 0); end e: 0 bottom, 1 top
    jk = ( (sa === 1) ? (1 | (e ? 2 : 0)) : (0 | (e ? 2 : 0)) );
    nk = ( (sa === 1) ? (0 | (e ? 2 : 0)) : (1 | (e ? 2 : 0)) );
    return { jk: jk, nd: { k: nk, d: 1 } };
  }
  jk = ( (sa === 1) ? (2 | (e ? 1 : 0)) : (0 | (e ? 1 : 0)) );
  nk = ( (sa === 1) ? (0 | (e ? 1 : 0)) : (2 | (e ? 1 : 0)) );
  return { jk: jk, nd: { k: nk, d: 0 } };
}

// Geometry of a lift: junction corners of the two far parts (at the two
// ends of the main cut line) and the new port descriptors of the ends' part.
function liftGeo(Q, ax, c, sb, Pb) {
  if (ax === 0) {
    // far part left or right of x = c; Pb split horizontally: Pb[0] bottom, Pb[1] top.
    var fr = (sb === 1) ? 1 : 0;
    return { j0k: (fr | 0), j1k: (fr | 2), n0: { k: ((1 - fr) | 0), d: 1 }, n1: { k: ((1 - fr) | 2), d: 1 } };
  }
  var ft = (sb === 1) ? 2 : 0;
  return { j0k: (ft | 0), j1k: (ft | 1), n0: { k: ((2 - ft) | 0), d: 0 }, n1: { k: ((2 - ft) | 1), d: 0 } };
}

function nbAcross(cell, ax, toward) {
  // the cell on the other side of the cut line (toward: +1 or -1)
  return ( ax ? [cell[0], cell[1] + toward] : [cell[0] + toward, cell[1]] );
}

// The checks of wRun that do not recurse: the one-interior and corner jobs
// of the plan are solvable for these port colours.
function localOK(Q, s, t, A, Bd, ca, cb, P) {
  var pA = cellOf(Q, A, ca), pB = cellOf(Q, Bd, cb);
  if (P.kind === "sep") {
    var Pt = P.Pt, ss = sideOfCell(Q, P.ax, P.c, s), as = sideOfCell(Q, P.ax, P.c, cornerCell(Q, A.k));
    var portS = ( (as === ss) ? pA : pB ), portT = ( (as === ss) ? pB : pA );
    return ( compat(Pt[ss], portS, s) && compat(Pt[1 - ss], portT, t) );
  }
  if (P.kind === "peel") {
    var cX = ( (P.X === A) ? ca : cb ), pX = ( (P.X === A) ? pA : pB ), cY = ( (P.X === A) ? cb : ca );
    var np = cellOf(P.Ac, P.pg.nd, cX), jc = nbAcross(np, P.ax, ( (P.sa === 0) ? 1 : -1 ));
    if ( process.env.DTRAP && dtrap(P.Ac, s, t, P.Y, P.pg.nd, cY, cX) ) { return false; }
    return ( invC(P.Bs, pX, jc) === null );
  }
  if (P.kind === "zoom") {
    var z = P.z, c1 = ( (P.x1 === A) ? ca : cb ) ^ ( even(P.z.R1) ? 0 : 1 ), c2 = ( (P.x1 === A) ? cb : ca ) ^ ( even(P.z.R2) ? 0 : 1 );
    var p1 = ( (P.x1 === A) ? pA : pB ), p2 = ( (P.x1 === A) ? pB : pA );
    var n1 = cellOf(z.Qd, z.n1, c1), n2 = cellOf(z.Qd, z.n2, c2);
    var j1 = ( (z.n1.d === 1) ? [n1[0] + ( (z.n1.k & 1) ? 1 : -1 ), n1[1]] : [n1[0], n1[1] + ( (z.n1.k & 2) ? 1 : -1 )] );
    var j2 = ( (z.n2.d === 1) ? [n2[0] + ( (z.n2.k & 1) ? 1 : -1 ), n2[1]] : [n2[0], n2[1] + ( (z.n2.k & 2) ? 1 : -1 )] );
    if ( process.env.DTRAP && dtrap(z.Qd, s, t, z.n1, z.n2, c1, c2) ) { return false; }
    return ( (invC(z.R1, p1, j1) === null) && (invC(z.R2, p2, j2) === null) );
  }
  if (P.kind === "lift") {
    var c0 = ( (P.X0 === A) ? ca : cb ) ^ ( even(P.Pb[0]) ? 0 : 1 ), c1b = ( (P.X0 === A) ? cb : ca ) ^ ( even(P.Pb[1]) ? 0 : 1 ), q0 = ( (P.X0 === A) ? pA : pB ), q1 = ( (P.X0 === A) ? pB : pA );
    var m0 = cellOf(P.Ac, P.lg.n0, c0), m1 = cellOf(P.Ac, P.lg.n1, c1b);
    var tow = ( (inB(P.Pb[0], nbAcross(m0, P.ax, 1))) ? 1 : -1 );
    if ( process.env.DTRAP && dtrap(P.Ac, s, t, P.lg.n0, P.lg.n1, c0, c1b) ) { return false; }
    return ( (invC(P.Pb[0], q0, nbAcross(m0, P.ax, tow)) === null) && (invC(P.Pb[1], q1, nbAcross(m1, P.ax, tow)) === null) );
  }
  return true;
}

function wRun(Q, s, t, A, Bd, ca, cb, P) {
  var pA = cellOf(Q, A, ca), pB = cellOf(Q, Bd, cb);
  if (P.kind === "sep") {
    var Pt = P.Pt, ss = sideOfCell(Q, P.ax, P.c, s), as = sideOfCell(Q, P.ax, P.c, cornerCell(Q, A.k));
    var portS = ( (as === ss) ? pA : pB ), portT = ( (as === ss) ? pB : pA ), BS = Pt[ss], BT = Pt[1 - ss];
    if ( !compat(BS, portS, s) || !compat(BT, portT, t) ) { return false; }
    return ( SZ.S(BS, portS, s) && SZ.S(BT, portT, t) );
  }
  if (P.kind === "peel") {
    var X = P.X, cX = ( (X === A) ? ca : cb ), pX = ( (X === A) ? pA : pB ), cY = ( (X === A) ? cb : ca );
    // new port colour: C on Bs from pX to the junction; Bs even, so the
    // junction has the other colour and the new port the colour of pX.
    var np = cellOf(P.Ac, P.pg.nd, cX), jc = nbAcross(np, P.ax, ( (P.sa === 0) ? 1 : -1 ));
    if (invC(P.Bs, pX, jc) !== null) { return false; }
    return W(P.Ac, s, t, P.Y, P.pg.nd, cY, cX);
  }
  if (P.kind === "zoomP") {
    var cXp = ( (P.X === A) ? ca : cb ), cYp = ( (P.X === A) ? cb : ca ), pY = ( (P.X === A) ? pB : pA );
    // R_Y from pY to its meeting cell with R_0 (colour by parity of R_Y).
    var bY = ( even(P.RY) ? (1 - col(pY)) : col(pY) );
    var gY = ( (col(P.mc.r1[0]) === bY) ? P.mc.r1[0] : P.mc.r1[1] ), gi2 = ( same(gY, P.mc.r1[0]) ? 0 : 1 ), h0 = P.mc.r2[gi2];
    // R_0 from h0 to the junction next to the new port.
    var b0 = ( even(P.R0) ? (1 - col(h0)) : col(h0) );
    var nc = cands(P.z.Qd, P.nNew), jc2 = nc.map(function (zz) { return ( (P.nNew.d === 1) ? [zz[0] + ( (P.nNew.k & 1) ? 1 : -1 ), zz[1]] : [zz[0], zz[1] + ( (P.nNew.k & 2) ? 1 : -1 )] ); });
    var jn = ( (col(jc2[0]) === b0) ? jc2[0] : jc2[1] ), nn = nc[ ( same(jn, jc2[0]) ? 0 : 1 ) ];
    if ( (invC(P.RY, pY, gY) !== null) || (invC(P.R0, h0, jn) !== null) ) { return false; }
    return W(P.z.Qd, s, t, P.kX, P.nNew, cXp, col(nn));
  }
  if (P.kind === "zoom") {
    var z = P.z, c1 = ( (P.x1 === A) ? ca : cb ) ^ ( even(P.z.R1) ? 0 : 1 ), c2 = ( (P.x1 === A) ? cb : ca ) ^ ( even(P.z.R2) ? 0 : 1 );
    var p1 = ( (P.x1 === A) ? pA : pB ), p2 = ( (P.x1 === A) ? pB : pA );
    var n1 = cellOf(z.Qd, z.n1, c1), n2 = cellOf(z.Qd, z.n2, c2);
    var j1 = ( (z.n1.d === 1) ? [n1[0] + ( (z.n1.k & 1) ? 1 : -1 ), n1[1]] : [n1[0], n1[1] + ( (z.n1.k & 2) ? 1 : -1 )] );
    var j2 = ( (z.n2.d === 1) ? [n2[0] + ( (z.n2.k & 1) ? 1 : -1 ), n2[1]] : [n2[0], n2[1] + ( (z.n2.k & 2) ? 1 : -1 )] );
    if ( (invC(z.R1, p1, j1) !== null) || (invC(z.R2, p2, j2) !== null) ) { return false; }
    return W(z.Qd, s, t, z.n1, z.n2, c1, c2);
  }
  // lift
  var c0 = ( (P.X0 === A) ? ca : cb ) ^ ( even(P.Pb[0]) ? 0 : 1 ), c1b = ( (P.X0 === A) ? cb : ca ) ^ ( even(P.Pb[1]) ? 0 : 1 ), q0 = ( (P.X0 === A) ? pA : pB ), q1 = ( (P.X0 === A) ? pB : pA );
  var m0 = cellOf(P.Ac, P.lg.n0, c0), m1 = cellOf(P.Ac, P.lg.n1, c1b);
  var tow = ( (inB(P.Pb[0], nbAcross(m0, P.ax, 1))) ? 1 : -1 );
  var k0 = nbAcross(m0, P.ax, tow), k1 = nbAcross(m1, P.ax, tow);
  if ( (invC(P.Pb[0], q0, k0) !== null) || (invC(P.Pb[1], q1, k1) !== null) ) { return false; }
  return W(P.Ac, s, t, P.lg.n0, P.lg.n1, c0, c1b);
}

//----------------------------------------------------------------------------
// T
//----------------------------------------------------------------------------

// within distance 1 of a corner of B
function nearCorner(B, p) {
  for (var k = 0; k < 4; k++) {
    var c = cornerCell(B, k);
    if ( Math.abs(c[0] - p[0]) + Math.abs(c[1] - p[1]) <= 1 ) { return true; }
  }
  return false;
}
function invT(B, s, t) {
  if (!shapeOK(B)) { return "shape"; }
  if ( !inB(B, s) || !inB(B, t) || same(s, t) ) { return "cells"; }
  if (!compat(B, s, t)) { return "colour"; }
  return null;
}

var tmemo = new Map();
function T(B, s, t) {
  if (LS(B)) { st("T leaf"); return true; }
  var key = [B.w, B.h, (B.x0 + B.y0) & 1, s[0] - B.x0, s[1] - B.y0, t[0] - B.x0, t[1] - B.y0].join(",");
  if (tmemo.has(key)) { return tmemo.get(key); }
  var svT = CALLER;
  CALLER = B;
  var r = Trun(B, s, t);
  CALLER = svT;
  tmemo.set(key, r);
  if (!r) { fail("T no plan " + Math.max(B.w, B.h) + "x" + Math.min(B.w, B.h), { B: B, s: s, t: t });
    if (process.env.TLIST) { console.error(JSON.stringify({ w: B.w, h: B.h, par: B.x0, s: [s[0] - B.x0, s[1]], t: [t[0] - B.x0, t[1]] })); } }
  return r;
}

function Trun(B, s, t) {
  var ax, i, c, Pt, lens = [B.w, B.h];
  // sep
  for (ax = 0; ax < 2; ax++) {
    var cs = mids(lens[ax]);
    for (i = 0; i < cs.length; i++) {
      c = cs[i]; Pt = parts(B, ax, c);
      if ( !shapeOK(Pt[0]) || !shapeOK(Pt[1]) ) { continue; }
      var ss = sideOfCell(B, ax, c, s);
      if (ss === sideOfCell(B, ax, c, t)) { continue; }
      var lo = ( (ss === 0) ? s : t ), hi = ( (ss === 0) ? t : s ), W0 = lens[1 - ax];
      var ks = [0, 1, W0 - 1, W0 - 2];
      for (var j = 0; j < 4; j++) {
        var j0 = ( ax ? [B.x0 + ks[j], B.y0 + c - 1] : [B.x0 + c - 1, B.y0 + ks[j]] ), j1 = nbAcross(j0, ax, 1);
        if ( same(j0, lo) || same(j1, hi) || !compat(Pt[0], j0, lo) || !compat(Pt[1], j1, hi) ) { continue; }
        st("T sep");
        return ( SZ.S(Pt[0], j0, lo) && SZ.S(Pt[1], j1, hi) );
      }
    }
  }
  // zoom: quadrant at corner K with both ends; R1 and R2 chained.
  for (var K = 0; K < 4; K++) {
    var cu = mids(B.w), cv = mids(B.h);
    for (i = 0; i < cu.length; i++) { for (var jj = 0; jj < cv.length; jj++) { for (var sp = 0; sp < 2; sp++) {
      var z = zoomGeo(B, K, cu[i], cv[jj], sp);
      if (z === null) { continue; }
      if ( !inB(z.Qd, s) || !inB(z.Qd, t) || !even(z.Qd) ) { continue; }
      if ( even(B) && ( !even(z.R1) || !even(z.R2) ) ) { continue; }
      if (!childOK(z.Qd, s, t, z.n1, z.n2)) { continue; }
      for (var a = 0; a < 2; a++) {
        var r = tZoomBit(B, s, t, z, a);
        if (r) { st("T zoom"); return true; }
      }
    } } }
  }
  if (process.env.NOUTURN) { return false; }
  // uturn: ends on one side of a cut; the other side a C between the two
  // ends of the cut line; S layout on the ends' side.
  for (ax = 0; ax < 2; ax++) {
    var cs2 = mids(lens[ax]);
    for (i = 0; i < cs2.length; i++) {
      c = cs2[i]; Pt = parts(B, ax, c);
      if ( !shapeOK(Pt[0]) || !shapeOK(Pt[1]) ) { continue; }
      var sa = sideOfCell(B, ax, c, s);
      if (sa !== sideOfCell(B, ax, c, t)) { continue; }
      var Ac = Pt[sa], Rs = Pt[1 - sa];
      if ( !even(Ac) || ( even(B) && !even(Rs) ) ) { continue; }
      var lg = liftGeo(B, ax, c, sa, null);
      if (!childOK(Ac, s, t, lg.n0, lg.n1)) { continue; }
      if ( process.env.SWIDE && (lens[1 - ax] < ( (sa === 0) ? c : (lens[ax] - c) )) ) { continue; }
      for (var a2 = 0; a2 < 2; a2++) {
        // C on Rs between its corners at the two ends of the cut line.
        var m0 = cellOf(Ac, lg.n0, 1 - a2);
        var tow = ( sa === 0 ? 1 : -1 ), k0 = nbAcross(m0, ax, tow);
        var b1 = ( even(Rs) ? (1 - col(k0)) : col(k0) );
        var m1c = cands(Ac, lg.n1), k1c = m1c.map(function (zz) { return nbAcross(zz, ax, tow); });
        var k1 = ( (col(k1c[0]) === b1) ? k1c[0] : k1c[1] ), m1 = nbAcross(k1, ax, -tow);
        if (invC(Rs, k0, k1) !== null) { continue; }
        if (W(Ac, s, t, lg.n0, lg.n1, col(m0), col(m1))) { st("T uturn"); return true; }
      }
    }
  }
  return false;
}

function tZoomBit(B, s, t, z, a) {
  // R1 from the junction next to n1 to its corner next to R2; R2 from there
  // to the junction next to n2.
  var n1 = cellOf(z.Qd, z.n1, 1 - a);
  var j1 = ( (z.n1.d === 1) ? [n1[0] + ( (z.n1.k & 1) ? 1 : -1 ), n1[1]] : [n1[0], n1[1] + ( (z.n1.k & 2) ? 1 : -1 )] );
  // The cells where R1 and R2 meet: R1's corner farthest along the shared
  // boundary from the quadrant (two candidates each side, chosen by colour).
  var meet = meetCells(z);
  var b1 = ( even(z.R1) ? (1 - col(j1)) : col(j1) );
  var g = ( (col(meet.r1[0]) === b1) ? meet.r1[0] : meet.r1[1] ), gi = ( same(g, meet.r1[0]) ? 0 : 1 ), h1 = meet.r2[gi];
  var b2 = ( even(z.R2) ? (1 - col(h1)) : col(h1) );
  var n2c = cands(z.Qd, z.n2), j2c = n2c.map(function (zz) { return ( (z.n2.d === 1) ? [zz[0] + ( (z.n2.k & 1) ? 1 : -1 ), zz[1]] : [zz[0], zz[1] + ( (z.n2.k & 2) ? 1 : -1 )] ); });
  var j2 = ( (col(j2c[0]) === b2) ? j2c[0] : j2c[1] ), n2 = n2c[ ( same(j2, j2c[0]) ? 0 : 1 ) ];
  if ( (invC(z.R1, j1, g) !== null) || (invC(z.R2, h1, j2) !== null) ) { return false; }
  return W(z.Qd, s, t, z.n1, z.n2, col(n1), col(n2));
}

// Meeting cells of R1 and R2 of a zoom (pairs of adjacent cells, two choices).
function meetCells(z) {
  var R1 = z.R1, R2 = z.R2;
  // R1 and R2 share a boundary segment; the meeting cells are at its end away
  // from the quadrant: the corner of R1 and of R2 there and the next cells.
  var best = null;
  for (var k1 = 0; k1 < 4; k1++) {
    var a = cornerCell(R1, k1);
    for (var k2 = 0; k2 < 4; k2++) {
      var b = cornerCell(R2, k2);
      if ( Math.abs(a[0] - b[0]) + Math.abs(a[1] - b[1]) !== 1 ) { continue; }
      // the boundary between them: a vertical or horizontal adjacency
      var dx = b[0] - a[0], dy = b[1] - a[1];
      var stepA = ( (dx !== 0) ? [0, ( (k1 & 2) ? -1 : 1 )] : [( (k1 & 1) ? -1 : 1 ), 0] );
      best = { r1: [a, [a[0] + stepA[0], a[1] + stepA[1]]], r2: [b, [b[0] + stepA[0], b[1] + stepA[1]]] };
    }
  }
  return best;
}

//----------------------------------------------------------------------------
// Enumeration
//----------------------------------------------------------------------------

module.exports = { W: W, wPlan: wPlan, wPlan0: wPlan0, localOK: localOK, childOK: childOK, layout: layout, cands: cands,
                   cellOf: cellOf, cornerCell: cornerCell, zoomGeo: zoomGeo, peelGeo: peelGeo, liftGeo: liftGeo, parts: parts,
                   sideOfCell: sideOfCell, mids: mids, trapped: trapped, stdFrames: stdFrames, canonW: canonW, STD: STD,
                   T: T, Trun: Trun, setCollect: function (a) { COLLECT = a; } };

if (require.main === module) {
  if (process.env.STATE) {
    var A0 = JSON.parse(process.env.STATE);
    console.log("dtrap", dtrap(A0[0], A0[1], A0[2], A0[3], A0[4], A0[5], A0[6]));
    console.log("result", W(A0[0], A0[1], A0[2], A0[3], A0[4], A0[5], A0[6]));
    process.exit(0);
  }
  var t0 = Date.now(), cnt = 0;
  var layDesc = { O: [{ k: 1, d: 1 }, { k: 2, d: 0 }], P: [{ k: 1, d: 1 }, { k: 2, d: 1 }], S: [{ k: 0, d: 0 }, { k: 1, d: 0 }] };
  for (var w = 4; w <= N; w++) {
    for (var h = 4; h <= N; h++) {
      if ( (w > 3 * h) || (h > 3 * w) ) { continue; }
      if ( ONLY && !ONLY.some(function (zz) { return ( (zz[0] === w) && (zz[1] === h) ); }) ) { continue; }
      if ( process.env.MAXASP && (Math.max(w, h) > Number(process.env.MAXASP) * Math.min(w, h)) ) { continue; }
      for (var par = 0; par < 2; par++) {
        var B = { x0: par, y0: 0, w: w, h: h }, n = w * h, cells = [];
        for (var ii = 0; ii < n; ii++) { cells.push([par + (ii % w), Math.floor(ii / w)]); }
        if (MODE === "T") {
          for (var i1 = 0; i1 < n; i1++) { for (var i2 = i1 + 1; i2 < n; i2++) {
            if (invT(B, cells[i1], cells[i2]) !== null) { continue; }
          if ( process.env.BOTHINT && ( nearCorner(B, cells[i1]) || nearCorner(B, cells[i2]) ) ) { continue; }
            cnt++;
            T(B, cells[i1], cells[i2]);
          } }
        } else {
          if (!even(B)) { continue; }
          var D = layDesc[MODE];
          if ( (MODE === "S") && process.env.SWIDE && (w < h) ) { continue; }
          for (var j1 = 0; j1 < n; j1++) { for (var j2 = j1 + 1; j2 < n; j2++) {
            var s1 = cells[j1], t1 = cells[j2];
            if (!childOK(B, s1, t1, D[0], D[1])) { continue; }
            cnt++;
            if (process.env.PLANCHK) {
              if ( !LZ(B) && (wPlan(B, s1, t1, D[0], D[1]) === null) ) {
                fail("no plan " + MODE + " " + Math.max(w, h) + "x" + Math.min(w, h), { B: B, s: s1, t: t1 });
                if (process.env.NPDUMP) { NPD.push([w, h, s1[0] - par, s1[1], t1[0] - par, t1[1]].join(",")); }
              }
              continue;
            }
            if (process.env.SOMECOL) {
              // some admissible colouring succeeds; else feasible (exception) or not
              var cly = ( (col(s1) !== col(t1)) ? [[0, 1], [1, 0]] : [[1 - col(s1), 1 - col(s1)]] );
              var okany = cly.some(function (cc) { return W(B, s1, t1, D[0], D[1], cc[0], cc[1]); });
              if (okany) { st("somecol ok"); continue; }
              var fey = cly.some(function (cc) {
                var pa = cellOf(B, D[0], cc[0]), pb = cellOf(B, D[1], cc[1]);
                return ( twoFeasible(B, s1, pa, pb, t1) || twoFeasible(B, s1, pb, pa, t1) );
              });
              st( fey ? "somecol EXC" : "somecol infeasible" );
              if (fey) { fail("somecol exc " + MODE + " " + Math.max(w, h) + "x" + Math.min(w, h), { B: B, s: s1, t: t1 }); }
              if (process.env.LISTEXC) {
                console.error(JSON.stringify({ L: MODE, w: w, h: h, par: par, s: [s1[0] - par, s1[1]], t: [t1[0] - par, t1[1]], feasible: fey }));
              }
              continue;
            }
            if (process.env.SMALLEXC) {
              // per colouring: rules succeed, or feasible (exception), or infeasible
              var clx = ( (col(s1) !== col(t1)) ? [[0, 1], [1, 0]] : [[1 - col(s1), 1 - col(s1)]] );
              clx.forEach(function (cc) {
                if ( process.env.DTRAP && dtrap(B, s1, t1, D[0], D[1], cc[0], cc[1]) ) { st("small dtrap skipped"); return; }
                var okr = W(B, s1, t1, D[0], D[1], cc[0], cc[1]);
                if (okr) { st("small ok"); return; }
                var pa = cellOf(B, D[0], cc[0]), pb = cellOf(B, D[1], cc[1]);
                var fe = ( twoFeasible(B, s1, pa, pb, t1) || twoFeasible(B, s1, pb, pa, t1) );
                st( fe ? "small EXC" : "small infeasible" );
                if ( process.env.LISTINF && !fe ) {
                  console.error(JSON.stringify({ L: MODE, w: w, h: h, par: par, s: [s1[0] - par, s1[1]], t: [t1[0] - par, t1[1]], cc: cc, pa: [pa[0] - par, pa[1]], pb: [pb[0] - par, pb[1]] }));
                }
                if (fe) { fail("exc " + MODE + " " + Math.max(w, h) + "x" + Math.min(w, h), { B: B, s: s1, t: t1, cc: cc }); }
                if ( process.env.LISTEXC && fe ) {
                  console.error(JSON.stringify({ L: MODE, w: w, h: h, par: par, s: [s1[0] - par, s1[1]], t: [t1[0] - par, t1[1]], cc: cc, pa: [pa[0] - par, pa[1]], pb: [pb[0] - par, pb[1]] }));
                }
              });
              continue;
            }
            var cl = ( (col(s1) !== col(t1)) ? [[0, 1], [1, 0]] : [[1 - col(s1), 1 - col(s1)]] ), okw = false;
            if (process.env.EVERYCOL) {
              // every admissible colouring on its own (parents fix the child's colours)
              okw = cl.every(function (cc) {
                if ( process.env.DTRAP && dtrap(B, s1, t1, D[0], D[1], cc[0], cc[1]) ) { st("dtrap skipped"); return true; }
                var r1 = W(B, s1, t1, D[0], D[1], cc[0], cc[1]);
                if (!r1) { st("everycol fail " + ( (col(s1) !== col(t1)) ? "even" : "odd" )); }
                return r1;
              });
            }
            else {
              for (var ci = 0; (ci < cl.length) && !okw; ci++) { okw = W(B, s1, t1, D[0], D[1], cl[ci][0], cl[ci][1]); }
            }
            if (!okw) {
              fail("all-states " + MODE + " " + Math.max(w, h) + "x" + Math.min(w, h), { B: B, s: s1, t: t1 });
              if (process.env.LISTF) {
                // feasibility of the state itself (either colouring, either pairing)
                var fe = cl.some(function (cc) {
                  var pa = cellOf(B, D[0], cc[0]), pb = cellOf(B, D[1], cc[1]);
                  return ( twoFeasible(B, s1, pa, pb, t1) || twoFeasible(B, s1, pb, pa, t1) );
                });
                console.error(JSON.stringify({ L: MODE, w: w, h: h, par: par, s: [s1[0] - par, s1[1]], t: [t1[0] - par, t1[1]], feasible: fe }));
              }
            }
          } }
        }
      }
    }
  }
  var fl = {};
  SZ.fails.forEach(function (v, k) { fl[k] = v; });
  if (process.env.NPDUMP) { require("fs").writeFileSync(process.env.NPDUMP, NPD.join("\n") + "\n"); }
  if (process.env.SDUMP) { require("fs").writeFileSync(process.env.SDUMP, Array.from(SDUMPSET).join("\n") + "\n"); }
  if (process.env.SMALLDUMP) {
    var lines = [];
    REACHSMALL.forEach(function (v, k) { lines.push(k + "," + ( v ? 1 : 0 )); });
    require("fs").writeFileSync(process.env.SMALLDUMP, lines.join("\n") + "\n");
  }
  if (process.env.REACHDUMP) { require("fs").writeFileSync(process.env.REACHDUMP, Array.from(REACH).join("\n") + "\n"); }
  if (process.env.SPROFILE) { var o = {}; SPROF.forEach(function (v, k) { o[k] = v; }); fl.__sprofile = o; }
  console.log(JSON.stringify({ N: N, mode: MODE, count: cnt, stats: SZ.stats, fails: fl, secs: (Date.now() - t0) / 1000 }, null, 1));
}
