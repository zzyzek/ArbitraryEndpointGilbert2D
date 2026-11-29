// SPDX-License-Identifier: CC0-1.0
//
// gen_zleaf.js
//
// Two-path leaf table of the one-interior-end construction
// (lean/StGilbert/OneLeafData.lean). Box w x h at the origin, even area,
// sides >= 4, and max side <= 7 or (min side <= 7 and max side <= 8). pi in
// {(0,0), (1,0), (0,1)}. Arrangements:
//
//   tabZo  (Z leaf, w >= h): port p1 at (w-1, 0 or 1), port p2 at
//          (0 or 1, h-1);
//   tabZs  (U-turn leaf, any w, h): p1 at (w-1, 0 or 1), p2 at
//          (w-1, h-1 or h-2).
//
// Port colours from a bit: even class (col x != col pi) p1 has colour bit,
// p2 the other; odd class (col x == col pi) both have colour 1 - col pi.
// Each port is the first cell of its pair with its colour.
//
// Rows: exactly the required situations, keyed by key5(pi, x), sorted: x off
// pi and the four candidate port cells, and even class, or odd class with
// pi = (0,0). Value (bit, flag, n1, m1, m2): with the ports of the bit, path
// 1 runs from pi to p1 (flag 0) or p2 (flag 1) with n1 moves (word m1), path
// 2 from the other port to x (word m2). Moves in base 4 as in gen_leaf.js.
//
// usage: node gen_zleaf.js OUT.lean
//
"use strict";

var fs  = require("fs"),
    zzn = require("./vendor/zzn.js");

function col(p) { return ((p[0] + p[1]) & 1); }
function same(p, q) { return ( (p[0] === q[0]) && (p[1] === q[1]) ); }
function rc(p) { return [p[1], p[0]]; }
function xy(P) { return P.map(function (q) { return [q[1], q[0]]; }); }
function key5(a, b) { return ((((a[0] * 32) + a[1]) * 32 + b[0]) * 32 + b[1]); }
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
function orient(P, a) { return ( same(P[0], a) ? P : P.slice().reverse() ); }

function cands(w, h, opp) {
  return [[[w - 1, 0], [w - 1, 1]], ( opp ? [[0, h - 1], [1, h - 1]] : [[w - 1, h - 1], [w - 1, h - 2]] )];
}
function portsOf(w, h, opp, pi, x, bit) {
  var odd = ( col(x) === col(pi) ), c1 = ( odd ? (1 - col(pi)) : bit ), c2 = ( odd ? (1 - col(pi)) : (1 - bit) ),
      cs = cands(w, h, opp);
  return [( (col(cs[0][0]) === c1) ? cs[0][0] : cs[0][1] ), ( (col(cs[1][0]) === c2) ? cs[1][0] : cs[1][1] )];
}

// Two-path cover check (independent of the solver).
//
function checkTwo(w, h, ends, paths) {
  var seen = new Set(), n = 0;
  for (var i = 0; i < 2; i++) {
    var P = paths[i];
    if ( !same(P[0], ends[i][0]) || !same(P[P.length - 1], ends[i][1]) ) { return "ends"; }
    for (var j = 0; j < P.length; j++) {
      var p = P[j];
      if ( (p[0] < 0) || (p[0] >= w) || (p[1] < 0) || (p[1] >= h) ) { return "outside"; }
      var k = p[1] * w + p[0];
      if (seen.has(k)) { return "repeat"; }
      seen.add(k); n++;
      if ( (j > 0) && ((Math.abs(p[0] - P[j - 1][0]) + Math.abs(p[1] - P[j - 1][1])) !== 1) ) { return "step"; }
    }
  }
  return ( (n === w * h) ? null : "count" );
}

function solve(w, h, pi, x, p1, p2) {
  for (var f = 0; f < 2; f++) {
    var a = ( f ? p2 : p1 ), b = ( f ? p1 : p2 );
    if (!zzn.decide(zzn.Instance(h, w, rc(pi), rc(a), rc(b), rc(x)))) { continue; }
    var r = zzn.solvePaths(h, w, [[rc(pi), 0], [rc(a), 0], [rc(b), 1], [rc(x), 1]]);
    if (r === null) { continue; }
    var P1 = orient(xy(r[0]), pi), P2 = orient(xy(r[1]), b);
    if ( !same(P1[P1.length - 1], a) ) { var t = P1; P1 = orient(P2, pi); P2 = orient(t, b); }
    var e = checkTwo(w, h, [[pi, a], [b, x]], [P1, P2]);
    if (e !== null) { throw new Error("bad cover " + e + " " + JSON.stringify([w, h, pi, x, p1, p2])); }
    return { flag: f, P1: P1, P2: P2 };
  }
  return null;
}

function isLeaf(w, h) { var a = Math.max(w, h), b = Math.min(w, h); return ( (a <= 7) || ((b <= 7) && (a <= 8)) ); }

var stats = { o: 0, s: 0, run: 0 };
function build(opp) {
  var tab = new Map();
  for (var w = 4; w <= 8; w++) {
    for (var h = 4; h <= 8; h++) {
      if ( !isLeaf(w, h) || (((w * h) % 2) !== 0) ) { continue; }
      if ( opp && (h > w) ) { continue; }
      var rows = [], cs = cands(w, h, opp), cand = cs[0].concat(cs[1]);
      [[0, 0], [0, 1], [1, 0]].forEach(function (pi) {
        for (var xi = 0; xi < w * h; xi++) {
          var x = [xi % w, Math.floor(xi / w)];
          if ( same(x, pi) || cand.some(function (p) { return same(p, x); }) ) { continue; }
          var odd = ( col(x) === col(pi) );
          if ( odd && !same(pi, [0, 0]) ) { continue; }
          var got = null, bit;
          for (bit = 0; bit < ( odd ? 1 : 2 ); bit++) {
            var ps = portsOf(w, h, opp, pi, x, bit);
            got = solve(w, h, pi, x, ps[0], ps[1]);
            if (got !== null) { break; }
          }
          if (got === null) { throw new Error("unsolved " + JSON.stringify([w, h, opp, pi, x])); }
          rows.push([key5(pi, x), bit, got.flag, got.P1.length - 1, moves(got.P1), moves(got.P2)]);
          if (opp) { stats.o++; } else { stats.s++; }
        }
      });
      rows.sort(function (a, b) { return a[0] - b[0]; });
      tab.set(w * 32 + h, rows);
    }
  }
  return tab;
}

var L = ["/-", "SPDX-License-Identifier: CC0-1.0", "Dedicated to the public domain under CC0 1.0 Universal.", "",
         "Generated by provable/gen_zleaf.js. Do not edit.", "-/", "", "namespace StGilbert.OneLeafData", ""];
function emit(tag, tab) {
  var names = [];
  tab.forEach(function (rows, sk) {
    var nm = tag + "_" + Math.floor(sk / 32) + "_" + (sk % 32);
    names.push("(" + sk + ", " + nm + ")");
    L.push("def " + nm + " : List (Nat × Nat × Bool × Nat × Nat × Nat) := [");
    L.push(rows.map(function (r) {
      return "  (" + r[0] + ", " + r[1] + ", " + ( r[2] ? "true" : "false" ) + ", " + r[3] + ", " + r[4].toString() + ", " + r[5].toString() + ")";
    }).join(",\n"));
    L.push("]", "");
  });
  L.push("def " + tag + " : List (Nat × List (Nat × Nat × Bool × Nat × Nat × Nat)) := [" + names.join(", ") + "]", "");
}
emit("tabZo", build(true));
emit("tabZs", build(false));
L.push("end StGilbert.OneLeafData");
fs.writeFileSync(process.argv[2], L.join("\n") + "\n");
console.log(JSON.stringify(stats));
