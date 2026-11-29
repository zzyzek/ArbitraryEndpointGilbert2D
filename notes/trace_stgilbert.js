// SPDX-License-Identifier: CC0-1.0
//
// trace_stgilbert.js
//
// Run js/stgilbert.js with logging hooks spliced into a copy of its source
// (the file itself is not changed) and print, as JSON, the recursion tree
// behind the final path: the frame chosen at the top box, every plan whose
// pieces appear in the final path, and every box finished by the IPS
// construction. Used by fig_algorithm.py.
//
// usage: node trace_stgilbert.js w h sx sy tx ty
//
"use strict";

var fs   = require("fs"),
    path = require("path");

var JS  = path.join(__dirname, "..", "js"),
    src = fs.readFileSync(path.join(JS, "stgilbert.js"), "utf8");

// Each hook is an exact piece of the source and what to put in its place.
// A missing piece is an error, so a changed source can't go unnoticed.
//
var hooks = [
  [ "  base.canonical = (",
    "  __T.frames.push({ B: B, s: s, t: t, F: F });\n  base.canonical = (" ],
  [ "    ctx.strict_left--;\n    return false;\n  }\n  return true;\n}",
    "    ctx.strict_left--;\n    return false;\n  }\n" +
    "  __T.plans.push({ loop: shape.loop, segs: segs.map(function (g) { return { box: g.box, a: g.a, b: g.b }; }) });\n" +
    "  return true;\n}" ],
  [ "  out_push_rc(ctx, B, p);\n  return true;",
    "  __T.exact.push({ B: B, s: s, t: t });\n  out_push_rc(ctx, B, p);\n  return true;" ]
];

hooks.forEach(function (h) {
  if (src.indexOf(h[0]) < 0) { throw new Error("hook not found: " + JSON.stringify(h[0])); }
  src = src.replace(h[0], h[1]);
});

var T   = { frames: [], plans: [], exact: [] },
    mod = { exports: {} },
    req = function (p) { return require( (p.charAt(0) === ".") ? path.join(JS, p) : p ); };

(new Function("require", "module", "exports", "__T", src))(req, mod, mod.exports, T);

var a   = process.argv.slice(2).map(Number),
    w   = a[0], h = a[1],
    res = mod.exports.stgilbert(w, h, a[2], a[3], a[4], a[5]);

if (res.status !== "ok") { console.log(JSON.stringify({ status: res.status, reason: res.reason })); process.exit(0); }

var P   = res.path,
    pos = {};

P.forEach(function (c, i) { pos[c[0] + "," + c[1]] = i; });

function in_box(B, c) {
  return ( (c[0] >= B.x0) && (c[0] < (B.x0 + B.w)) && (c[1] >= B.y0) && (c[1] < (B.y0 + B.h)) );
}

// Does the final path run from a to b inside B, covering all of B (full)
// or just staying inside it (a segment of a two-segment piece)?
//
function on_path(B, a, b, full) {
  var i = pos[a.x + "," + a.y],
      j = pos[b.x + "," + b.y];

  if (j < i) { return false; }
  if ( full && ((j - i + 1) !== (B.w * B.h)) ) { return false; }
  for (var k = i; k <= j; k++) {
    if (!in_box(B, P[k])) { return false; }
  }
  return true;
}

// Keep the plans the final path really follows. Stale plans (solved, then
// undone higher up) fail this unless they describe the same subpath.
//
var seen  = {},
    plans = T.plans.filter(function (pl) {
      var k   = pl.segs.length - 1,
          key = JSON.stringify(pl.segs);

      if (seen[key]) { return false; }
      seen[key] = true;
      return pl.segs.every(function (g, i) {
        return on_path(g.box, g.a, g.b, !( pl.loop && ((i === 0) || (i === k)) ));
      });
    });

var exact = T.exact.filter(function (e) { return on_path(e.B, e.s, e.t, true); });

console.log(JSON.stringify({
  status: "ok", w: w, h: h, s: [a[2], a[3]], t: [a[4], a[5]],
  stats: res.stats, path: P, top_frame: T.frames[0], plans: plans, exact: exact
}));
