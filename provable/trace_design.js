// SPDX-License-Identifier: CC0-1.0
//
// trace_design.js
//
// Run design.js on one instance and print, as JSON, the box tree (each box's
// depth, pieces, and chosen cut), the final path, and the first n candidate
// choices at the top box. Used by fig_design.py.
//
// usage: node trace_design.js w h sx sy tx ty [n]
//
"use strict";

var D = require("./design.js"),
    a = process.argv.slice(2).map(Number),
    w = a[0], h = a[1],
    r = D.construct(w, h, [a[2], a[3]], [a[4], a[5]]),
    n = ( (a.length > 6) ? a[6] : 8 );

if (r.status !== "ok") { console.log(JSON.stringify({ status: r.status, reason: r.reason })); process.exit(0); }

console.log(JSON.stringify({
  status: "ok", w: w, h: h, s: [a[2], a[3]], t: [a[4], a[5]], params: D.params,
  tree: r.stats.tree, path: r.path,
  top: D.explain_choices({ x0: 0, y0: 0, w: w, h: h }, [{ a: [a[2], a[3]], b: [a[4], a[5]] }], D.params.LOOKAHEAD, n)
}));
