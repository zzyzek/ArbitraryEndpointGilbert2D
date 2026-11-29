// SPDX-License-Identifier: CC0-1.0
//
// Run instances "w h sx sy tx ty" from stdin, one per line, and print
// "ok <cells> <diagonals> <fnv1a hash> <fallback>", or "<status>: <reason>".
// The module (default ../js/stgilbert.js) may be any implementation with the
// same result format, gilbert_ep.js included.
//
// usage: node batch.js [module] < instances.txt
//
"use strict";

var path = require("path"),
    fs   = require("fs"),
    mod  = require(path.resolve(process.argv[2] || path.join(__dirname, "../js/stgilbert.js"))),
    fn   = ( mod.stgilbert || mod.gilbert_ep ),
    out  = [];

fs.readFileSync(0, "utf8").split("\n").forEach(function (ln) {
  var v = ln.trim().split(/\s+/).map(Number);
  if ( (v.length !== 6) || v.some(isNaN) ) { return; }

  var r = fn(v[0], v[1], v[2], v[3], v[4], v[5]);
  if (r.status !== "ok") { out.push(r.status + ": " + r.reason); return; }

  var hh = 2166136261 >>> 0,
      nd = 0;
  for (var i = 0; i < r.x.length; i++) {
    if ( (i > 0) && (Math.abs(r.x[i] - r.x[i - 1]) === 1) && (Math.abs(r.y[i] - r.y[i - 1]) === 1) ) { nd++; }
    var s = r.x[i] + " " + r.y[i] + "\n";
    for (var k = 0; k < s.length; k++) { hh = Math.imul(hh ^ s.charCodeAt(k), 16777619) >>> 0; }
  }
  out.push("ok " + r.x.length + " " + nd + " " + ("00000000" + hh.toString(16)).slice(-8) +
           ( (r.stats && r.stats.fallback) ? " fallback" : "" ));
});
console.log(out.join("\n"));
