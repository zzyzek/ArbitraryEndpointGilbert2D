// SPDX-License-Identifier: CC0-1.0
//
// run_closure.js
//
// Test the closure lemma by running design.js on every IPS-accepted ordered
// pair (s, t) of each listed rectangle (exhaustive), or on n random pairs
// (sampled). Prints one JSON line per rectangle: counts by status, the worst
// straight run, the worst L2 dilation, the most two-path boxes at one depth,
// and up to 5 example failures.
//
// usage: node run_closure.js exhaustive WxH [WxH ...]
//        node run_closure.js sample N seed WxH [WxH ...]
//
"use strict";

var D = require("./design.js");

function longest_run(P) {
  var best = 1, run = 1;
  for (var i = 2; i < P.length; i++) {
    var dx0 = P[i - 1][0] - P[i - 2][0], dy0 = P[i - 1][1] - P[i - 2][1],
        dx1 = P[i][0] - P[i - 1][0],     dy1 = P[i][1] - P[i - 1][1];
    if ( (dx0 === dx1) && (dy0 === dy1) ) { run++; } else { run = 1; }
    if (run > best) { best = run; }
  }
  return (best + 1);
}

// Worst L2 dilation, max over i < j of |p_i - p_j|^2 / (j - i + 1).
//
function dilation(P) {
  var best = 0, n = P.length;
  for (var i = 0; i < n; i++) {
    for (var j = i + 1; j < n; j++) {
      var dx = P[i][0] - P[j][0], dy = P[i][1] - P[j][1],
          v  = ((dx * dx) + (dy * dy)) / (j - i + 1);
      if (v > best) { best = v; }
    }
  }
  return best;
}

// The most two-path boxes at one depth, counting only boxes that are not
// leaves (leaves are solved from a table; the dilation argument needs the
// bound above them).
//
// For long paths: the worst L2 dilation over pairs with index gap at most G
// (a lower bound on the full value).
//
function dilation_gap(P, G) {
  var best = 0, n = P.length;
  for (var i = 0; i < n; i++) {
    var jm = Math.min(n - 1, i + G);
    for (var j = i + 1; j <= jm; j++) {
      var dx = P[i][0] - P[j][0], dy = P[i][1] - P[j][1],
          v  = ((dx * dx) + (dy * dy)) / (j - i + 1);
      if (v > best) { best = v; }
    }
  }
  return best;
}

function two_per_depth(tree, minlong) {
  var c = {}, best = 0, L = Math.max(D.params.LEAF_MAX + 1, minlong || 0);
  tree.forEach(function (r) {
    if ( (r.k === 2) && (Math.max(r.B.w, r.B.h) >= L) ) {
      c[r.d] = (c[r.d] || 0) + 1;
      best   = Math.max(best, c[r.d]);
    }
  });
  return best;
}

function mulberry(seed) {
  return function () {
    seed |= 0; seed = (seed + 0x6D2B79F5) | 0;
    var t = Math.imul(seed ^ (seed >>> 15), 1 | seed);
    t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
    return (((t ^ (t >>> 14)) >>> 0) / 4294967296);
  };
}

function run_size(w, h, pairs, do_dil) {
  var cnt = { ok: 0, stuck: 0, invalid: 0, rejected: 0 },
      ex  = [],
      agg = { maxrun: 0, maxrun_inst: null, dil: 0, dil_inst: null, two: 0, two_inst: null,
              two24: 0, two24_inst: null },
      t0  = Date.now();

  pairs.forEach(function (st) {
    var r = D.construct(w, h, st[0], st[1]);
    cnt[r.status]++;
    if (r.status === "ok") {
      var mr = longest_run(r.path), tp = two_per_depth(r.stats.tree);
      if (mr > agg.maxrun) { agg.maxrun = mr; agg.maxrun_inst = st; }
      if (tp > agg.two)    { agg.two = tp; agg.two_inst = st; }
      var t24 = two_per_depth(r.stats.tree, 24);
      if (t24 > agg.two24) { agg.two24 = t24; agg.two24_inst = st; }
      if (do_dil) {
        var dv = ( (r.path.length <= 4096) ? dilation(r.path) : dilation_gap(r.path, 4096) );
        if (dv > agg.dil) { agg.dil = dv; agg.dil_inst = st; }
      }
    }
    else if ( (r.status !== "rejected") && (ex.length < 5) ) {
      ex.push({ s: st[0], t: st[1], status: r.status, reason: r.reason,
                B: ( r.at ? r.at.B : null ), pieces: ( r.at ? r.at.pieces : null ) });
    }
  });
  return { size: [w, h], n: pairs.length, counts: cnt, agg: agg, examples: ex,
           secs: ((Date.now() - t0) / 1000) };
}

function all_pairs(w, h) {
  var out = [], ips = require("./ips.js");
  for (var a = 0; a < (w * h); a++) {
    for (var b = 0; b < (w * h); b++) {
      if (a === b) { continue; }
      var s = [a % w, Math.floor(a / w)], t = [b % w, Math.floor(b / w)];
      if (ips.acceptable(w, h, s, t)) { out.push([s, t]); }
    }
  }
  return out;
}

function sample_pairs(w, h, n, rnd) {
  var out = [], ips = require("./ips.js");
  while (out.length < n) {
    var s = [Math.floor(rnd() * w), Math.floor(rnd() * h)],
        t;

    // Half the samples put t within distance 3 of s (s and t in one box for
    // many levels, the hard case); the rest are uniform.
    //
    if (rnd() < 0.5) {
      t = [s[0] + Math.floor(rnd() * 7) - 3, s[1] + Math.floor(rnd() * 7) - 3];
      if ( (t[0] < 0) || (t[0] >= w) || (t[1] < 0) || (t[1] >= h) ) { continue; }
    }
    else {
      t = [Math.floor(rnd() * w), Math.floor(rnd() * h)];
    }
    if (ips.acceptable(w, h, s, t)) { out.push([s, t]); }
  }
  return out;
}

var argv = process.argv.slice(2),
    mode = argv[0],
    sizes, n, rnd;

if (mode === "exhaustive") { sizes = argv.slice(1); }
else { n = Number(argv[1]); rnd = mulberry(Number(argv[2])); sizes = argv.slice(3); }

sizes.forEach(function (sz) {
  var wh = sz.split("x").map(Number),
      w  = wh[0], h = wh[1],
      ps = ( (mode === "exhaustive") ? all_pairs(w, h) : sample_pairs(w, h, n, rnd) ),
      res = run_size(w, h, ps, true);

  res.dil_kind = ( ((w * h) <= 4096) ? "all pairs" : "index gap <= 4096" );
  console.log(JSON.stringify(res));
});
