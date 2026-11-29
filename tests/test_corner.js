// SPDX-License-Identifier: CC0-1.0
//
// For every w x h up to N x N and every frame (corner plus major direction)
// whose endpoints are color compatible, compare stgilbert with the Gilbert
// curve in that frame. Frames where the Gilbert curve itself is not a valid
// orthogonal path ending at t are counted separately; there stgilbert only
// has to return a valid path.
//
// usage: node test_corner.js N
//
"use strict";

var stg = require("../js/stgilbert.js"),
    g2d = require("./gilbert2d.js");

var N     = +(process.argv[2] || 16),
    same  = 0, diff = 0, refbad = 0, refbad_ok = 0;

for (var w = 1; w <= N; w++) {
  for (var h = 1; h <= N; h++) {
    var seen = {};
    [[0, 0], [w - 1, 0], [0, h - 1], [w - 1, h - 1]].forEach(function (c) {
      var ix = ( (c[0] === 0) ? 1 : -1 ),
          iy = ( (c[1] === 0) ? 1 : -1 );

      [[ix * w, 0, 0, iy * h, w], [0, iy * h, ix * w, 0, h]].forEach(function (f) {
        var L  = f[4],
            tx = c[0] + ((L - 1) * Math.sign(f[0])),
            ty = c[1] + ((L - 1) * Math.sign(f[1])),
            k  = [c[0], c[1], tx, ty].join(",");

        if ( ((c[0] === tx) && (c[1] === ty)) || seen[k] )  { return; }
        seen[k] = true;
        if (!stg.compatible(w, h, c[0], c[1], tx, ty))      { return; }

        var P     = g2d.generate2d(c[0], c[1], f[0], f[1], f[2], f[3], []),
            last  = P[P.length - 1],
            valid = ( (last[0] === tx) && (last[1] === ty) );

        for (var i = 1; i < P.length; i++) {
          if ((Math.abs(P[i][0] - P[i - 1][0]) + Math.abs(P[i][1] - P[i - 1][1])) !== 1) { valid = false; }
        }

        var r = stg.stgilbert(w, h, c[0], c[1], tx, ty);
        if (!valid) {
          refbad++;
          if (r.status === "ok") { refbad_ok++; }
          return;
        }
        if ( (r.status === "ok") && (JSON.stringify(r.path) === JSON.stringify(P)) ) { same++; }
        else {
          diff++;
          if (diff <= 10) { console.log("MISMATCH", w, h, c, [tx, ty], r.status, r.reason || ""); }
        }
      });
    });
  }
}
console.log("identical:", same, "different:", diff,
            "gilbert2d not a valid s-t path:", refbad, "(stgilbert ok on", refbad_ok + ")");
