// SPDX-License-Identifier: CC0-1.0
//
// Random instances "w h sx sy tx ty", with the generator and seeds of the
// gilbert_ep sweeps (test_sweep.js, test_thin.js).
//
// usage: node gen_instances.js rand K M [seed]    w, h uniform in [1, M]
//        node gen_instances.js thin K [seed]      one side in [2,14], other in [10,159]
//
"use strict";

var mode = process.argv[2],
    K    = +process.argv[3],
    seed = 0,
    out  = [];

function rnd(n) {
  seed = (seed + 0x6D2B79F5) | 0;
  var z = Math.imul(seed ^ (seed >>> 15), 1 | seed);
  z = (z + Math.imul(z ^ (z >>> 7), 61 | z)) ^ z;
  return (((z ^ (z >>> 14)) >>> 0) % n);
}

if (mode === "rand") {
  var M = +process.argv[4];
  seed = +(process.argv[5] || 7);
  for (var i = 0; i < K; i++) {
    var w = 1 + rnd(M), h = 1 + rnd(M);
    out.push([w, h, rnd(w), rnd(h), rnd(w), rnd(h)].join(" "));
  }
}
else {
  seed = +(process.argv[4] || 99);
  for (var j = 0; j < K; j++) {
    var a  = 2 + rnd(13), b = 10 + rnd(150),
        ww = ( (j & 1) ? a : b ),
        hh = ( (j & 1) ? b : a );
    out.push([ww, hh, rnd(ww), rnd(hh), rnd(ww), rnd(hh)].join(" "));
  }
}
console.log(out.join("\n"));
