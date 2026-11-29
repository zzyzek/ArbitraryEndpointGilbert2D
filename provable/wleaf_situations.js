// SPDX-License-Identifier: CC0-1.0
//
// wleaf_situations.js
//
// Feasibility of every two-path leaf situation the general rules can
// produce. A situation: a box with even area and sides 4..8 (not 8 x 8),
// free ends s != t of different colours with no corner cell next to both,
// and a port arrangement: each port near a corner, on one of the two edges
// at that corner, at the first offset 0..3 along that edge with the
// required colour that is not an end. Arrangements: both ports at the two
// corners of one edge, on that edge ("same"), or at opposite corners on
// any edges ("opp"). The colour bit swaps the port colours. A situation
// passes if one of the two colour variants has a two-path cover with
// either pairing (zzn.decide).
//
// usage: node wleaf_situations.js
//
"use strict";

var zzn = require("./vendor/zzn.js");

function col(p) { return ((p[0] + p[1]) & 1); }
function same(p, q) { return ( (p[0] === q[0]) && (p[1] === q[1]) ); }

// Cells along edge e from corner k: e = 0 along x, 1 along y.
function walkCell(w, h, k, e, d) {
  var x = ( k[0] ? (w - 1) : 0 ), y = ( k[1] ? (h - 1) : 0 );
  if (e === 0) { x += ( k[0] ? -d : d ); } else { y += ( k[1] ? -d : d ); }
  return [x, y];
}
function port(w, h, k, e, c, s, t) {
  for (var d = 0; d < 4; d++) {
    var p = walkCell(w, h, k, e, d);
    if ( (col(p) === c) && !same(p, s) && !same(p, t) ) { return p; }
  }
  return null;
}
function trapped(w, h, s, t) {
  var cs = [[0, 0], [w - 1, 0], [0, h - 1], [w - 1, h - 1]];
  return cs.some(function (c) {
    return ( (Math.abs(s[0] - c[0]) + Math.abs(s[1] - c[1]) === 1) && (Math.abs(t[0] - c[0]) + Math.abs(t[1] - c[1]) === 1) );
  });
}
function rc(p) { return [p[1], p[0]]; }
function feasible(w, h, s, t, p, q) {
  if ( same(p, q) || same(p, s) || same(p, t) || same(q, s) || same(q, t) ) { return false; }
  return ( zzn.decide(zzn.Instance(h, w, rc(s), rc(p), rc(q), rc(t))) ||
           zzn.decide(zzn.Instance(h, w, rc(s), rc(q), rc(p), rc(t))) );
}

var K = [[0, 0], [1, 0], [0, 1], [1, 1]];
var arrs = [];
// same: corners of one edge, ports on that edge.
arrs.push({ tag: "same bottom", kp: K[0], ep: 0, kq: K[1], eq: 0 });
arrs.push({ tag: "same top", kp: K[2], ep: 0, kq: K[3], eq: 0 });
arrs.push({ tag: "same left", kp: K[0], ep: 1, kq: K[2], eq: 1 });
arrs.push({ tag: "same right", kp: K[1], ep: 1, kq: K[3], eq: 1 });
// opp: two diagonals, any edges.
[[K[0], K[3]], [K[1], K[2]]].forEach(function (dg, i) {
  [0, 1].forEach(function (ep) { [0, 1].forEach(function (eq) {
    arrs.push({ tag: "opp" + i + " " + ep + eq, kp: dg[0], ep: ep, kq: dg[1], eq: eq });
  }); });
});

var t0 = Date.now(), tot = 0, bad = 0, badBy = {}, ex = [];
for (var w = 4; w <= 8; w++) {
  for (var h = 4; h <= 8; h++) {
    if ( ((w * h) % 2) !== 0 ) { continue; }
    if ( (w === 8) && (h === 8) ) { continue; }
    var n = w * h;
    for (var i = 0; i < n; i++) {
      for (var j = i + 1; j < n; j++) {
        var s = [i % w, Math.floor(i / w)], t = [j % w, Math.floor(j / w)];
        if (trapped(w, h, s, t)) { continue; }
        var sameCol = ( col(s) === col(t) );
        if ( sameCol && !process.env.ODD ) { continue; }
        if ( !sameCol && process.env.ODD ) { continue; }
        for (var ai = 0; ai < arrs.length; ai++) {
          var A = arrs[ai], ok = false, any = false;
          for (var c = 0; c < 2; c++) {
            // Different-colour ends: ports of different colours, bit c. Same-colour
            // ends (odd parent): both ports of the other colour, no bit.
            if ( sameCol && (c === 1) ) { break; }
            var cp = ( sameCol ? (1 - col(s)) : c ), cq = ( sameCol ? (1 - col(s)) : (1 - c) );
            var p = port(w, h, A.kp, A.ep, cp, s, t), q = port(w, h, A.kq, A.eq, cq, s, t);
            if ( (p === null) || (q === null) ) { continue; }
            any = true;
            if (feasible(w, h, s, t, p, q)) { ok = true; break; }
          }
          tot++;
          if (!ok) {
            bad++;
            var key = w + "x" + h + " " + A.tag;
            badBy[key] = (badBy[key] || 0) + 1;
            if (ex.length < 40) { ex.push({ w: w, h: h, s: s, t: t, arr: A.tag, any: any }); }
          }
        }
      }
    }
  }
}
console.log(JSON.stringify({ situations: tot, infeasible: bad, byShapeArr: badBy, ex: ex, secs: (Date.now() - t0) / 1000 }));
