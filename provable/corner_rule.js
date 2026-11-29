// SPDX-License-Identifier: CC0-1.0
//
// corner_rule.js
//
// The corner-endpoint construction (step 2 of notes/lean-plan.md), with the
// explicit cut and junction formulas the Lean proof will use. Checks, for
// every box shape up to a size bound and every one-path job whose two ends
// sit at or next to two different corners and are colour compatible, that
// each rule application gives children meeting the invariant, and that
// every leaf job is solvable (one-path leaves: colour compatibility, which
// suffices for sides >= 4; two-path strip leaves: zzn.decide).
//
// usage: node corner_rule.js MAXSIDE [LEAF]
//
"use strict";

var zzn = require("./vendor/zzn.js");

var ALPHA = 3,
    LEAF  = Number(process.argv[3] || 11);

function col(p) { return ((p[0] + p[1]) & 1); }
function same(p, q) { return ( (p[0] === q[0]) && (p[1] === q[1]) ); }

// Corner index of a near-corner cell of box B (the corner cell or one of its
// two border neighbours), or -1.
//
function corner_of(B, p) {
  var rx = p[0] - B.x0, ry = p[1] - B.y0;
  var cx = ( (rx <= 1) ? 0 : ( (rx >= B.w - 2) ? 1 : -1 ) ),
      cy = ( (ry <= 1) ? 0 : ( (ry >= B.h - 2) ? 1 : -1 ) );
  if ( (cx < 0) || (cy < 0) ) { return -1; }
  var dx = ( (cx === 0) ? rx : (B.w - 1 - rx) ),
      dy = ( (cy === 0) ? ry : (B.h - 1 - ry) );
  if ( (dx + dy) > 1 ) { return -1; }
  return (cx + (2 * cy));
}

function in_box(B, p) {
  return ( (p[0] >= B.x0) && (p[0] < B.x0 + B.w) && (p[1] >= B.y0) && (p[1] < B.y0 + B.h) );
}

function compat(B, a, b) {
  if ( ((B.w * B.h) % 2) === 0 ) { return (col(a) !== col(b)); }
  var m = ((B.x0 + B.y0) & 1);
  return ( (col(a) === m) && (col(b) === m) );
}

function shape_ok(B) {
  return ( (B.w >= 4) && (B.h >= 4) && (B.w <= ALPHA * B.h) && (B.h <= ALPHA * B.w) );
}

// Invariant for a one-path job.
//
function inv1(B, a, b) {
  if (!shape_ok(B)) { return "shape"; }
  if ( (!in_box(B, a)) || (!in_box(B, b)) ) { return "outside"; }
  var ka = corner_of(B, a), kb = corner_of(B, b);
  if ( (ka < 0) || (kb < 0) ) { return "not near a corner"; }
  if (ka === kb) { return "same corner"; }
  if (!compat(B, a, b)) { return "colour"; }
  return null;
}

// Work in the box's own frame: "along" is the long axis (ties: x).
//
function frame(B) {
  var ax = ( (B.w >= B.h) ? 0 : 1 );
  return { ax: ax, L: ( (ax === 0) ? B.w : B.h ), M: ( (ax === 0) ? B.h : B.w ),
           o: ( (ax === 0) ? B.x0 : B.y0 ), q: ( (ax === 0) ? B.y0 : B.x0 ) };
}
function cell(F, al, ac) { return ( (F.ax === 0) ? [al, ac] : [ac, al] ); }
function along(F, p) { return ( (F.ax === 0) ? p[0] : p[1] ); }
function across(F, p) { return ( (F.ax === 0) ? p[1] : p[0] ); }
function sub(B, F, al0, alLen, ac0, acLen) {
  return ( (F.ax === 0) ? { x0: al0, y0: ac0, w: alLen, h: acLen } : { x0: ac0, y0: al0, w: acLen, h: alLen } );
}

// Junction pair across a cut perpendicular to "along" at relative position c,
// at across-end e (0 low, 1 high) with offset k along the cut line.
//
function junc(F, c, e, k) {
  var ac = ( (e === 0) ? (F.q + k) : (F.q + F.M - 1 - k) );
  return [ cell(F, F.o + c - 1, ac), cell(F, F.o + c, ac) ];
}

var stats = { c1: 0, c2a: 0, c2b: 0, strip_leaf: 0, leaf1: 0 },
    memo  = new Map(),
    smemo = new Map();

function fail(msg, B, a, b) { throw new Error(msg + " " + JSON.stringify({ B: B, a: a, b: b })); }

function key(B, a, b) {
  return [B.w, B.h, (B.x0 + B.y0) & 1, a[0] - B.x0, a[1] - B.y0, b[0] - B.x0, b[1] - B.y0].join(",");
}

function check1(B, a, b) {
  var e = inv1(B, a, b);
  if (e !== null) { fail("invariant: " + e, B, a, b); }
  if (Math.max(B.w, B.h) <= LEAF) { stats.leaf1++; return; }
  var k = key(B, a, b);
  if (memo.has(k)) { return; }
  memo.set(k, true);

  var F  = frame(B), L = F.L, M = F.M,
      la = along(F, a) - F.o, lb = along(F, b) - F.o,
      ea = ( ((la <= 1) ? 0 : 1) ), eb = ( ((lb <= 1) ? 0 : 1) );

  if (ea !== eb) {
    // Case 1: the ends sit at opposite ends of the long axis. Cut across it
    // near the middle; c even when M is odd. Junction at across-end 0, colour
    // opposite to the end on the low side.
    //
    stats.c1++;
    var c0 = Math.floor(L / 2), c = ( ( ((M % 2) === 1) && ((c0 % 2) === 1) ) ? (c0 - 1) : c0 ),
        lo = ( (ea === 0) ? a : b ), hi = ( (ea === 0) ? b : a ),
        j  = junc(F, c, 0, 0);
    if (col(j[0]) === col(lo)) { j = junc(F, c, 0, 1); }
    check1(sub(B, F, F.o, c, F.q, M), lo, j[0]);
    check1(sub(B, F, F.o + c, L - c, F.q, M), j[1], hi);
    return;
  }

  // Case 2: both ends at the same end of the long axis (the two corners of a
  // short side). Mirror so that end is along = 0.
  //
  var flip = (ea === 1);
  var A = ( (across(F, a) - F.q) <= 1 ) ? a : b,
      Bc = ( A === a ) ? b : a;

  // 2a: cut the short axis at r (even when L is odd); junction at the far
  // end of the long axis, colour opposite to A.
  //
  var r0 = Math.floor(M / 2), r = ( ( ((L % 2) === 1) && ((r0 % 2) === 1) ) ? (r0 - 1) : r0 );
  if ( (r >= 4) && ((M - r) >= 4) && (L <= ALPHA * r) && (L <= ALPHA * (M - r)) ) {
    stats.c2a++;
    var farAl = ( flip ? F.o : (F.o + L - 1) ), farAl1 = ( flip ? (F.o + 1) : (F.o + L - 2) );
    var u = cell(F, farAl, F.q + r - 1), v = cell(F, farAl, F.q + r);
    if (col(u) === col(A)) { u = cell(F, farAl1, F.q + r - 1); v = cell(F, farAl1, F.q + r); }
    // Rotate the frame: the short-axis cut is a cut "along" the across axis.
    var lowB  = ( (F.ax === 0) ? { x0: B.x0, y0: B.y0, w: B.w, h: r } : { x0: B.x0, y0: B.y0, w: r, h: B.h } ),
        highB = ( (F.ax === 0) ? { x0: B.x0, y0: B.y0 + r, w: B.w, h: B.h - r } : { x0: B.x0 + r, y0: B.y0, w: B.w - r, h: B.h } );
    check1(lowB, A, u);
    check1(highB, v, Bc);
    return;
  }

  // 2b: U-turn. Cut the long axis at c (even, c <= 3 floor(M/2), c <= L/2):
  // the side holding both ends gets a two-path strip (A -> j1, j2 -> Bc), the
  // other side the one-path job j1' -> j2'. The strip is then cut along the
  // short axis at floor(M/2) into two one-path jobs, or is a leaf.
  //
  stats.c2b++;
  var cmax = Math.min(Math.floor(L / 2), ALPHA * Math.floor(M / 2)),
      cs   = ( ((cmax % 2) === 0) ? cmax : (cmax - 1) );
  if (cs < 4) { fail("2b: no even c", B, a, b); }
  // Strip occupies along [0, cs) (or the mirror [L - cs, L)).
  var s0 = ( flip ? (F.o + L - cs) : F.o ), h0 = ( flip ? F.o : (F.o + cs) ),
      jAl = ( flip ? (F.o + L - cs) : (F.o + cs - 1) ), jAlOut = ( flip ? (jAl - 1) : (jAl + 1) );
  var j1 = cell(F, jAl, F.q), j1o = cell(F, jAlOut, F.q);
  if (col(j1) === col(A)) { j1 = cell(F, jAl, F.q + 1); j1o = cell(F, jAlOut, F.q + 1); }
  var j2 = cell(F, jAl, F.q + M - 1), j2o = cell(F, jAlOut, F.q + M - 1);
  if (col(j2) === col(Bc)) { j2 = cell(F, jAl, F.q + M - 2); j2o = cell(F, jAlOut, F.q + M - 2); }

  var strip = sub(B, F, s0, cs, F.q, M),
      rest  = sub(B, F, h0, L - cs, F.q, M);
  check1(rest, j1o, j2o);

  if (Math.max(strip.w, strip.h) <= LEAF) {
    stats.strip_leaf++;
    if (!shape_ok(strip)) { fail("strip leaf shape", B, a, b); }
    var rc = function (p) { return [p[1] - strip.y0, p[0] - strip.x0]; };
    var sk = [strip.w, strip.h, (strip.x0 + strip.y0) & 1].concat(rc(A), rc(j1), rc(j2), rc(Bc)).join(","),
        ok = ( smemo.has(sk) ? smemo.get(sk) : zzn.decide(zzn.Instance(strip.h, strip.w, rc(A), rc(j1), rc(j2), rc(Bc))) );
    smemo.set(sk, ok);
    if (!ok) { fail("strip leaf unsolvable", B, a, b); }
    return;
  }
  var rr = Math.floor(M / 2);
  var sLow  = ( (F.ax === 0) ? { x0: strip.x0, y0: strip.y0, w: strip.w, h: rr } : { x0: strip.x0, y0: strip.y0, w: rr, h: strip.h } ),
      sHigh = ( (F.ax === 0) ? { x0: strip.x0, y0: strip.y0 + rr, w: strip.w, h: strip.h - rr } : { x0: strip.x0 + rr, y0: strip.y0, w: strip.w - rr, h: strip.h } );
  check1(sLow, A, j1);
  check1(sHigh, j2, Bc);
}

// All near-corner cells of a box.
//
function near_cells(B) {
  var out = [];
  for (var x = 0; x < B.w; x++) {
    for (var y = 0; y < B.h; y++) {
      var p = [B.x0 + x, B.y0 + y];
      if (corner_of(B, p) >= 0) { out.push(p); }
    }
  }
  return out;
}

var N = Number(process.argv[2] || 60), jobs = 0, t0 = Date.now();
for (var w = 4; w <= N; w++) {
  for (var h = 4; h <= N; h++) {
    if ( (w > ALPHA * h) || (h > ALPHA * w) ) { continue; }
    [0, 1].forEach(function (par) {
      var B = { x0: par, y0: 0, w: w, h: h }, cells = near_cells(B);
      cells.forEach(function (a) {
        cells.forEach(function (b) {
          if (inv1(B, a, b) !== null) { return; }
          jobs++;
          check1(B, a, b);
        });
      });
    });
  }
}
console.log(JSON.stringify({ maxside: N, leaf: LEAF, top_jobs: jobs, states: memo.size, stats: stats,
                             secs: (Date.now() - t0) / 1000 }));
