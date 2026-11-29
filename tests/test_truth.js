// SPDX-License-Identifier: CC0-1.0
//
// Compare stgilbert with brute-force ground truth: lines
// "w h sx sy tx ty feasible|infeasible" from brute_diag.c.
//
// usage: node test_truth.js truth.txt
//
"use strict";

var stg  = require("../js/stgilbert.js"),
    fs   = require("fs"),
    L    = fs.readFileSync(process.argv[2], "utf8").trim().split("\n"),
    c    = { both: 0, none: 0, miss: 0, bogus: 0, fallback: 0 },
    miss = [];

L.forEach(function (ln) {
  var f    = ln.split(" "),
      v    = f.slice(0, 6).map(Number),
      feas = (f[6] === "feasible"),
      r    = stg.stgilbert(v[0], v[1], v[2], v[3], v[4], v[5]),
      ok   = (r.status === "ok");

  if (ok && r.stats.fallback) { c.fallback++; }
  if      (feas && ok)         { c.both++; }
  else if ( (!feas) && (!ok) ) { c.none++; }
  else if (feas)               { c.miss++; miss.push(ln + " -> " + r.status + " " + r.reason); }
  else                         { c.bogus++; }
});
console.log(JSON.stringify(c));
miss.slice(0, 20).forEach(function (m) { console.log("  " + m); });
