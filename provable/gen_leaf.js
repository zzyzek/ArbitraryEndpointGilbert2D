// SPDX-License-Identifier: CC0-1.0
//
// gen_leaf.js
//
// Leaf tables for the Lean proof of the corner construction
// (lean/StGilbert/LeafData.lean).
//
// leaf1: every one-path job on a box at the origin with 4 <= h <= w <= 11,
//        w <= 3h, ends a, b at or next to two different corners, colour
//        compatible. Solved by the st-Gilbert reference (js/stgilbert.js).
// leaf2: every two-path strip job of the U-turn rule (case 2b) on a cs x M
//        strip, cs even, 4 <= cs <= 10, 4 <= M <= 11, cs <= 3M, M <= 3cs:
//        A at or next to corner (0, 0), Bc at or next to corner (0, M-1),
//        j1 = (cs-1, k1), j2 = (cs-1, M-1-k2) with k1, k2 in {0, 1} chosen as
//        in the rule; A, Bc satisfy the parent's colour condition for some
//        parity of the parent's long side. Solved by zzn.solvePaths.
//
// A path is stored as its start cell and its moves, base 4, first move in
// the lowest digit: 0 = +x, 1 = -x, 2 = +y, 3 = -y.
//
// Also reports, per table, the longest straight run inside a leaf path and
// whether any leaf path has a straight segment as long as the box side in
// its direction (the run theorem needs none).
//
// usage: node gen_leaf.js [OUT.lean]
//
"use strict";

var fs  = require("fs"),
    zzn = require("./vendor/zzn.js"),
    stg = require("../js/stgilbert.js");

function col(p) { return ((p[0] + p[1]) & 1); }

function near_cells(w, h, cx, cy) {
  var x = ( cx ? (w - 1) : 0 ), y = ( cy ? (h - 1) : 0 ),
      dx = ( cx ? -1 : 1 ), dy = ( cy ? -1 : 1 );
  return [ [x, y], [x + dx, y], [x, y + dy] ];
}

function compat0(w, h, a, b) {
  if ( ((w * h) % 2) === 0 ) { return (col(a) !== col(b)); }
  return ( (col(a) === 0) && (col(b) === 0) );
}

function check_paths(w, h, ends, paths) {
  var seen = new Set(), n = 0;
  for (var i = 0; i < paths.length; i++) {
    var P = paths[i];
    if ( (P[0][0] !== ends[i][0][0]) || (P[0][1] !== ends[i][0][1]) ) { return "start"; }
    var e = P[P.length - 1];
    if ( (e[0] !== ends[i][1][0]) || (e[1] !== ends[i][1][1]) ) { return "end"; }
    for (var j = 0; j < P.length; j++) {
      var p = P[j];
      if ( (p[0] < 0) || (p[0] >= w) || (p[1] < 0) || (p[1] >= h) ) { return "outside"; }
      var k = p[1] * w + p[0];
      if (seen.has(k)) { return "repeat"; }
      seen.add(k); n++;
      if (j > 0) {
        var q = P[j - 1], d = Math.abs(p[0] - q[0]) + Math.abs(p[1] - q[1]);
        if (d !== 1) { return "step"; }
      }
    }
  }
  return ( (n === (w * h)) ? null : "count" );
}

// Longest straight run (cells) of a path, and whether some straight segment
// spans the whole box side in its direction.
//
function runs(w, h, P) {
  var best = 1, full = false, len = 1, dir = -1;
  for (var j = 1; j < P.length; j++) {
    var d = ( (P[j][0] !== P[j - 1][0]) ? 0 : 1 );
    if (d === dir) { len++; }
    else           { len = 2; dir = d; }
    if (len > best) { best = len; }
    if ( ((dir === 0) && (len >= w)) || ((dir === 1) && (len >= h)) ) { full = true; }
  }
  return { run: best, full: full };
}

function moves(P) {
  var m = 0n, b = 1n;
  for (var j = 1; j < P.length; j++) {
    var dx = P[j][0] - P[j - 1][0], dy = P[j][1] - P[j - 1][1],
        d  = ( (dx === 1) ? 0 : ( (dx === -1) ? 1 : ( (dy === 1) ? 2 : 3 ) ) );
    m += BigInt(d) * b;
    b *= 4n;
  }
  return m;
}

function key4(a, b) { return ((((a[0] * 12) + a[1]) * 12 + b[0]) * 12 + b[1]); }

//----------------------------------------------------------------------------

var leaf1 = new Map(), st1 = { jobs: 0, run: 0, full: 0 };
for (var w = 4; w <= 11; w++) {
  for (var h = 4; h <= w; h++) {
    if (w > 3 * h) { continue; }
    var rows = [];
    [[false, false], [true, false], [false, true], [true, true]].forEach(function (ka) {
      [[false, false], [true, false], [false, true], [true, true]].forEach(function (kb) {
        if ( (ka[0] === kb[0]) && (ka[1] === kb[1]) ) { return; }
        near_cells(w, h, ka[0], ka[1]).forEach(function (a) {
          near_cells(w, h, kb[0], kb[1]).forEach(function (b) {
            if (!compat0(w, h, a, b)) { return; }
            var r = stg.stgilbert(w, h, a[0], a[1], b[0], b[1]);
            if (r.status !== "ok") { throw new Error("leaf1 " + JSON.stringify([w, h, a, b, r.reason])); }
            var P = r.path, e = check_paths(w, h, [[a, b]], [P]);
            if (e !== null) { throw new Error("leaf1 check " + e); }
            var R = runs(w, h, P);
            st1.jobs++;
            if (R.run > st1.run) { st1.run = R.run; }
            if (R.full) { st1.full++; }
            rows.push([key4(a, b), moves(P)]);
          });
        });
      });
    });
    leaf1.set(w * 12 + h, rows);
  }
}

// A path whose cells lie on one line.
//
function straight(P) {
  var d0 = [P[1][0] - P[0][0], P[1][1] - P[0][1]];
  for (var j = 2; j < P.length; j++) {
    if ( ((P[j][0] - P[j - 1][0]) !== d0[0]) || ((P[j][1] - P[j - 1][1]) !== d0[1]) ) { return false; }
  }
  return true;
}

// Two-path strip cover by two stacked blocks: rows [0, t) carry A -> j1,
// rows [t, M) carry j2 -> Bc, t >= 2 and M - t >= 2, so neither path is
// straight. First t (nearest the middle) for which both one-path blocks are
// solvable.
//
function stacked(cs, M, A, j1, j2, Bc) {
  var order = [];
  for (var d = 0; d < M; d++) {
    [Math.floor(M / 2) - d, Math.floor(M / 2) + d + 1].forEach(function (t) {
      if ( (t >= 2) && ((M - t) >= 2) && (order.indexOf(t) < 0) ) { order.push(t); }
    });
  }
  for (var i = 0; i < order.length; i++) {
    var t = order[i];
    if ( (A[1] >= t) || (j1[1] >= t) || (j2[1] < t) || (Bc[1] < t) ) { continue; }
    var lo = zzn.hamiltonianPath(t, cs, [A[1], A[0]], [j1[1], j1[0]]),
        hi = zzn.hamiltonianPath(M - t, cs, [j2[1] - t, j2[0]], [Bc[1] - t, Bc[0]]);
    if ( (lo === null) || (hi === null) ) { continue; }
    var P1 = lo.map(function (q) { return [q[1], q[0]]; }),
        P2 = hi.map(function (q) { return [q[1], q[0] + t]; });
    if ( (P1[0][0] !== A[0]) || (P1[0][1] !== A[1]) ) { P1.reverse(); }
    if ( (P2[0][0] !== j2[0]) || (P2[0][1] !== j2[1]) ) { P2.reverse(); }
    return [P1, P2];
  }
  return null;
}

var leaf2 = new Map(), st2 = { jobs: 0, run: 0, full: 0, restacked: 0 };
for (var cs = 4; cs <= 10; cs += 2) {
  for (var M = 4; M <= 11; M++) {
    if ( (cs > 3 * M) || (M > 3 * cs) ) { continue; }
    var rows2 = [];
    near_cells(cs, M, false, false).forEach(function (A) {
      near_cells(cs, M, false, true).forEach(function (Bc) {
        var ok = ( (col(A) !== col(Bc)) || ( ((M % 2) === 1) && (col(A) === 0) && (col(Bc) === 0) ) );
        if (!ok) { return; }
        var k1 = ( (col([cs - 1, 0]) === col(A)) ? 1 : 0 ),
            k2 = ( (col([cs - 1, M - 1]) === col(Bc)) ? 1 : 0 ),
            j1 = [cs - 1, k1], j2 = [cs - 1, M - 1 - k2];
        var rc = function (p) { return [p[1], p[0]]; },
            r  = zzn.solvePaths(M, cs, [ [rc(A), 0], [rc(j1), 0], [rc(j2), 1], [rc(Bc), 1] ]);
        if (r === null) { throw new Error("leaf2 " + JSON.stringify([cs, M, A, Bc])); }
        var xy = function (P, s) {
          var Q = P.map(function (q) { return [q[1], q[0]]; });
          return ( ((Q[0][0] === s[0]) && (Q[0][1] === s[1])) ? Q : Q.reverse() );
        };
        var P1 = xy(r[0], A), P2 = xy(r[1], j2), e = check_paths(cs, M, [[A, j1], [j2, Bc]], [P1, P2]);
        if (e !== null) { throw new Error("leaf2 check " + e); }
        if (straight(P1) || straight(P2)) {
          var alt = stacked(cs, M, A, j1, j2, Bc);
          if (alt === null) { throw new Error("leaf2 no stacked split " + JSON.stringify([cs, M, A, Bc])); }
          P1 = alt[0]; P2 = alt[1];
          if (check_paths(cs, M, [[A, j1], [j2, Bc]], [P1, P2]) !== null) { throw new Error("leaf2 stacked check"); }
          st2.restacked++;
        }
        if (straight(P1) || straight(P2)) { throw new Error("leaf2 straight piece"); }
        [P1, P2].forEach(function (P) {
          var R = runs(cs, M, P);
          if (R.run > st2.run) { st2.run = R.run; }
          if (R.full) { st2.full++; }
        });
        st2.jobs++;
        rows2.push([key4(A, Bc), P1.length - 1, moves(P1), moves(P2)]);
      });
    });
    leaf2.set(cs * 12 + M, rows2);
  }
}

console.log(JSON.stringify({ leaf1: st1, leaf2: st2 }));

var out = process.argv[2];
if (out) {
  var L = [];
  L.push("/-");
  L.push("SPDX-License-Identifier: CC0-1.0");
  L.push("Dedicated to the public domain under CC0 1.0 Universal.");
  L.push("");
  L.push("Generated by provable/gen_leaf.js. Do not edit.");
  L.push("-/");
  L.push("");
  L.push("namespace StGilbert.LeafData");
  L.push("");
  var names1 = [];
  leaf1.forEach(function (rows, sk) {
    var nm = "l1_" + Math.floor(sk / 12) + "_" + (sk % 12);
    names1.push("(" + sk + ", " + nm + ")");
    L.push("def " + nm + " : List (Nat × Nat) := [");
    L.push(rows.map(function (r) { return "  (" + r[0] + ", " + r[1].toString() + ")"; }).join(",\n"));
    L.push("]");
    L.push("");
  });
  L.push("/-- One-path leaf paths, keyed by `w * 12 + h`, then by the key of the ends. -/");
  L.push("def tab1 : List (Nat × List (Nat × Nat)) := [" + names1.join(", ") + "]");
  L.push("");
  var names2 = [];
  leaf2.forEach(function (rows, sk) {
    var nm = "l2_" + Math.floor(sk / 12) + "_" + (sk % 12);
    names2.push("(" + sk + ", " + nm + ")");
    L.push("def " + nm + " : List (Nat × Nat × Nat × Nat) := [");
    L.push(rows.map(function (r) { return "  (" + r[0] + ", " + r[1] + ", " + r[2].toString() + ", " + r[3].toString() + ")"; }).join(",\n"));
    L.push("]");
    L.push("");
  });
  L.push("/-- Two-path strip leaf paths, keyed by `cs * 12 + M`, then by the key of");
  L.push("`(A, Bc)`: moves of the first path, its move count, moves of the second. -/");
  L.push("def tab2 : List (Nat × List (Nat × Nat × Nat × Nat)) := [" + names2.join(", ") + "]");
  L.push("");
  L.push("end StGilbert.LeafData");
  fs.writeFileSync(out, L.join("\n") + "\n");
}
