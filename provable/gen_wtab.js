// SPDX-License-Identifier: CC0-1.0
//
// gen_wtab.js
//
// Table of stored covers for the canonical W jobs of the both-interior
// construction (lean/StGilbert/TwoLeafData.lean, used by Two.wTabT).
//
// Canonical W job: box U x V at the origin, even area, layout lp (false: O,
// true: P), ends a, b; port A at (U-1, 0) or (U-1, 1); port B at (0, V-1) or
// wB1 = (1, V-1) (O) / (0, V-2) (P). Exact ports of the Lean definitions
// InvW, wValid, cutsM, zLeaf are below.
//
// Rows: every InvW job (ends a < b in the order of key5) on a small box
// (short side <= 9, aspect <= 3) that is a leaf box (zLeaf) or has no valid
// W step. One admissible colouring per job (the first of bitA, bitB in
// 0..1 with a cover): ports of different colours if col a != col b, else both
// of colour 1 - col a. Value (bitA, bitB, flag, n1, m1, m2): path 1 from a to
// port B (flag) or port A with n1 moves (word m1), path 2 from the other port
// to b (word m2). Moves in base 4 as in gen_leaf.js.
//
// usage: node gen_wtab.js OUT.lean
//
"use strict";

var fs  = require("fs"),
    zzn = require("./vendor/zzn.js");

function col(p) { return ((p[0] + p[1]) & 1); }
function same(p, q) { return ( (p[0] === q[0]) && (p[1] === q[1]) ); }
function adj(p, q) { return ( (Math.abs(p[0] - q[0]) + Math.abs(p[1] - q[1])) === 1 ); }
function rc(p) { return [p[1], p[0]]; }
function xy(P) { return P.map(function (q) { return [q[1], q[0]]; }); }
function key5(a, b) { return ((((a[0] * 32) + a[1]) * 32 + b[0]) * 32 + b[1]); }
function moves(P) {
  var m = 0n, bb = 1n;
  for (var j = 1; j < P.length; j++) {
    var dx = P[j][0] - P[j - 1][0], dy = P[j][1] - P[j - 1][1],
        d  = ( (dx === 1) ? 0 : ( (dx === -1) ? 1 : ( (dy === 1) ? 2 : 3 ) ) );
    m += BigInt(d) * bb;
    bb *= 4n;
  }
  return m;
}
function orient(P, a) { return ( same(P[0], a) ? P : P.slice().reverse() ); }

//----------------------------------------------------------------------------
// Ports of the Lean definitions (Two.lean)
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
// Solving a stored job
//----------------------------------------------------------------------------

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
// Two paths a -> (flag ? pb : pa) and the other port -> b covering U x V.
function solve(U, V, a, b, pa, pb) {
  for (var f = 0; f < 2; f++) {
    var e1 = ( f ? pb : pa ), e2 = ( f ? pa : pb );
    if (!zzn.decide(zzn.Instance(V, U, rc(a), rc(e1), rc(e2), rc(b)))) { continue; }
    var r = zzn.solvePaths(V, U, [[rc(a), 0], [rc(e1), 0], [rc(e2), 1], [rc(b), 1]]);
    if (r === null) { continue; }
    var P1 = orient(xy(r[0]), a), P2 = orient(xy(r[1]), e2);
    if ( !same(P1[P1.length - 1], e1) ) { var tmp = P1; P1 = orient(P2, a); P2 = orient(tmp, e2); }
    var err = checkTwo(U, V, [[a, e1], [e2, b]], [P1, P2]);
    if (err !== null) { throw new Error("bad cover " + err + " " + JSON.stringify([U, V, a, b, pa, pb])); }
    return { flag: f, P1: P1, P2: P2 };
  }
  return null;
}

var stats = { leaf: 0, exc: 0 }, excList = [];
function build(lp) {
  var tab = new Map();
  for (var U = 4; U <= 27; U++) {
    for (var V = 4; V <= 27; V++) {
      if ( (Math.min(U, V) > 9) || !shapeOK(U, V) || !even(U, V) ) { continue; }
      var leaf = zLeaf(U, V), rows = [];
      for (var i = 0; i < U * V; i++) {
        for (var j = 0; j < U * V; j++) {
          var a = [i % U, Math.floor(i / U)], b = [j % U, Math.floor(j / U)];
          if (key5(a, b) >= key5(b, a)) { continue; }
          if (!invW(lp, U, V, a, b)) { continue; }
          if ( !leaf && (wPlan(lp, U, V, a, b) !== null) ) { continue; }
          var got = null, bits = null;
          for (var ba = 0; (ba < 2) && (got === null); ba++) {
            for (var bb = 0; (bb < 2) && (got === null); bb++) {
              var pa = ( ba ? [U - 1, 1] : [U - 1, 0] ), pb = ( bb ? wB1(lp, V) : [0, V - 1] );
              var okc = ( (col(a) !== col(b)) ? (col(pa) !== col(pb)) : ( (col(pa) === 1 - col(a)) && (col(pb) === 1 - col(a)) ) );
              if (!okc) { continue; }
              got = solve(U, V, a, b, pa, pb);
              if (got !== null) { bits = [ba, bb]; }
            }
          }
          if (got === null) { throw new Error("unsolved " + JSON.stringify([lp, U, V, a, b])); }
          rows.push([key5(a, b), bits[0], bits[1], got.flag, got.P1.length - 1, moves(got.P1), moves(got.P2)]);
          if (leaf) { stats.leaf++; } else { stats.exc++; excList.push([lp, U, V, a, b]); }
        }
      }
      if (rows.length) {
        rows.sort(function (x, y) { return x[0] - y[0]; });
        tab.set(( lp ? 4096 : 0 ) + U * 64 + V, rows);
      }
    }
  }
  return tab;
}

var out = process.argv[2];
var L = ["/-", "SPDX-License-Identifier: CC0-1.0", "Dedicated to the public domain under CC0 1.0 Universal.", "",
         "Generated by provable/gen_wtab.js. Do not edit.", "-/", "", "namespace StGilbert.TwoLeafData", ""];
var names = [];
[false, true].forEach(function (lp) {
  build(lp).forEach(function (rows, sk) {
    var nm = "w" + ( lp ? "P" : "O" ) + "_" + Math.floor((sk % 4096) / 64) + "_" + (sk % 64);
    names.push("(" + sk + ", " + nm + ")");
    // chunks of at most 200 rows (long list literals exceed the recursion depth)
    var parts = [];
    for (var q = 0; q < rows.length; q += 200) {
      var pn = nm + "_" + (q / 200);
      parts.push(pn);
      L.push("def " + pn + " : List (Nat × Nat × Nat × Bool × Nat × Nat × Nat) := [");
      L.push(rows.slice(q, q + 200).map(function (r) {
        return "  (" + r[0] + ", " + r[1] + ", " + r[2] + ", " + ( r[3] ? "true" : "false" ) + ", " + r[4] + ", " + r[5].toString() + ", " + r[6].toString() + ")";
      }).join(",\n"));
      L.push("]", "");
    }
    L.push("def " + nm + " : List (Nat × Nat × Nat × Bool × Nat × Nat × Nat) :=", "  " + parts.join(" ++ "), "");
  });
});
L.push("/-- Rows per layout and shape: key `lp * 4096 + U * 64 + V`, then", "`(key5 s t, bitA, bitB, flag, n1, m1, m2)`. -/");
L.push("def tabW : List (Nat × List (Nat × Nat × Nat × Bool × Nat × Nat × Nat)) := [", "  " + names.join(",\n  "), "]", "", "end StGilbert.TwoLeafData", "");
if (out) { fs.writeFileSync(out, L.join("\n")); }
console.log(JSON.stringify(stats));
if (process.env.EXCDUMP) { fs.writeFileSync(process.env.EXCDUMP, excList.map(function (e) { return JSON.stringify(e); }).join("\n") + "\n"); }
