// SPDX-License-Identifier: CC0-1.0
//
// trace_steps.js
//
// Log, in order, every decision the search makes in the top box of one run
// of js/stgilbert.js: templates tried, junction candidates and the check
// that rejected each, plans solved or failed, and the straight cuts tried on
// a loop's shared piece. Hooks are spliced into a copy of the source (the
// file itself is not changed). Prints JSON lines, one per event.
//
// usage: node trace_steps.js w h sx sy tx ty
//
"use strict";

var fs   = require("fs"),
    path = require("path");

var JS  = path.join(__dirname, "..", "js"),
    src = fs.readFileSync(path.join(JS, "stgilbert.js"), "utf8");

var hooks = [

  // Depth of the recursion: 1 inside the top box.
  //
  [ "function gen(ctx, B, s, t) {",
    "function gen(ctx, B, s, t) { __T.depth++; try { return gen0(ctx, B, s, t); } finally { __T.depth--; } }\n" +
    "function gen0(ctx, B, s, t) {" ],

  [ "function plan_solve(ctx, shape) {",
    "function plan_solve(ctx, shape) {\n" +
    "  var d0 = __T.depth;\n" +
    "  __T.ev({ ev: \"solve\", segs: shape.segs.map(function (g) { return { box: g.box, a: g.a, b: g.b }; }), loop: shape.loop });\n" +
    "  var ok = plan_solve0(ctx, shape);\n" +
    "  __T.ev({ ev: \"solved\", ok: ok });\n" +
    "  return ok;\n" +
    "}\n" +
    "function plan_solve0(ctx, shape) {" ],

  [ "  var scheds = schedules(tmpl, is, it),",
    "  __T.ev({ ev: \"template\", F: F, kind: tmpl.kind, boxes: tmpl.boxes, gilbert: (tmpl.gilbert === true), mode: mode, strict: strict, is: is, it: it });\n" +
    "  var scheds = schedules(tmpl, is, it)," ],

  [ "          if ( (tmpl.kind === 2) && (loop_is_ccw(tmpl, sc, c0, cL) !== want_ccw) ) { continue; }\n" +
    "          if (!two_quick(X, s, c0.x, cL.y, t)) { continue; }",
    "          if ( (tmpl.kind === 2) && (loop_is_ccw(tmpl, sc, c0, cL) !== want_ccw) ) { __T.ev({ ev: \"lcand\", c0: c0, cL: cL, X: X, res: \"direction\" }); continue; }\n" +
    "          if (!two_quick(X, s, c0.x, cL.y, t)) { __T.ev({ ev: \"lcand\", c0: c0, cL: cL, X: X, res: \"two_quick\", why: __T.tq(X, s, c0.x, cL.y, t) }); continue; }\n" +
    "          __T.ev({ ev: \"lcand\", c0: c0, cL: cL, X: X, res: \"pass\" });" ],

  [ "function shape_into(plans, tmpl, sc, jn, s, t, need_diag, zzn_use, strict) {\n  var sh = plan_shape(tmpl, sc, jn, s, t, need_diag);\n  if (sh === null) { return; }",
    "function shape_into(plans, tmpl, sc, jn, s, t, need_diag, zzn_use, strict) {\n  __T.why = null;\n  var sh = plan_shape(tmpl, sc, jn, s, t, need_diag);\n" +
    "  if (sh === null) { __T.ev({ ev: \"shape\", jn: jn, res: \"rejected\", why: __T.why }); return; }\n" +
    "  if ( strict && (sh.forced > MAX_RUN) ) { __T.ev({ ev: \"shape\", jn: jn, res: \"long run\", forced: sh.forced }); }\n" +
    "  else { __T.ev({ ev: \"shape\", jn: jn, res: \"queued\" }); }" ],

  [ "      if (!ips_ok(B, a, b)) { return null; }",
    "      if (!ips_ok(B, a, b)) { __T.why = { ips: B, a: a, b: b }; return null; }" ],

  [ "    if (same_pt(a, b)) {\n      if ((B.w * B.h) !== 1) { return null; }",
    "    if (same_pt(a, b)) {\n      if ((B.w * B.h) !== 1) { __T.why = { same: B, a: a }; return null; }" ],

  [ "    else {\n      ndiag++;\n      pref = 2 * i;\n    }",
    "    else {\n      if (__T.why === null) { __T.why = { color: B, a: a, b: b }; }\n      ndiag++;\n      pref = 2 * i;\n    }" ],

  [ "    if (!gen(ctx, segs[i].box, segs[i].a, segs[i].b)) {\n      out_reset(ctx, start);",
    "    if (!gen(ctx, segs[i].box, segs[i].a, segs[i].b)) {\n      __T.ev({ ev: \"piece_fail\", i: i, box: segs[i].box, a: segs[i].a, b: segs[i].b, budget: ctx.budget_hit, over_local: (ctx.calls > ctx.local_limit) });\n      out_reset(ctx, start);" ],

  [ "  if ( shape.strict && (!shape.own) && (longest_run(ctx, start) > MAX_RUN) ) {",
    "  if ( shape.strict && (!shape.own) && (longest_run(ctx, start) > MAX_RUN) ) {\n    __T.ev({ ev: \"run_reject\", run: longest_run(ctx, start), xs: ctx.ox.slice(start), ys: ctx.oy.slice(start) });" ],

  [ "  for (var pass = 0; pass < ( strict ? 1 : 2 ); pass++) {",
    "  __T.ev({ ev: \"cuts\", B: B, s: s, xo: xo, xi: xi, t: t, cuts: cuts });\n" +
    "  for (var pass = 0; pass < ( strict ? 1 : 2 ); pass++) {" ],

  [ "      if ( (!compatible(P, s, xo)) || (!compatible(Q, xi, t)) ) { continue; }\n" +
    "      if ( (!ips_ok(P, s, xo)) || (!ips_ok(Q, xi, t)) )         { continue; }",
    "      if ( (!compatible(P, s, xo)) || (!compatible(Q, xi, t)) ) { __T.ev({ ev: \"cut\", P: P, Q: Q, res: \"color\" }); continue; }\n" +
    "      if ( (!ips_ok(P, s, xo)) || (!ips_ok(Q, xi, t)) )         { __T.ev({ ev: \"cut\", P: P, Q: Q, res: \"ips\" }); continue; }\n" +
    "      __T.ev({ ev: \"cut\", P: P, Q: Q, res: \"try\" });" ]
];

hooks.forEach(function (h) {
  if (src.indexOf(h[0]) < 0) { throw new Error("hook not found: " + JSON.stringify(h[0])); }
  src = src.replace(h[0], h[1]);
});

var events = [],
    mod    = { exports: {} },
    req    = function (p) { return require( (p.charAt(0) === ".") ? path.join(JS, p) : p ); },
    T      = { depth: 0, why: null, tq: null,
               ev: function (e) { if (T.depth === 1) { events.push(e); } } };

// Which part of two_quick failed: repeated endpoint, color count, or the
// endpoint pairs interleaving around the border.
//
src += "\n__T.tq = function (B, s, xo, xi, t) {\n" +
       "  var e = [s, xo, xi, t];\n" +
       "  for (var p = 0; p < 4; p++) { for (var q = p + 1; q < 4; q++) { if (same_pt(e[p], e[q])) { return \"repeated endpoint\"; } } }\n" +
       "  var box_ex = ( (((B.w * B.h) % 2) === 1) ? 1 : 0 );\n" +
       "  if ((path_excess(B, s, xo) + path_excess(B, xi, t)) !== box_ex) { return \"color count\"; }\n" +
       "  return \"interleave\";\n" +
       "};\n";

(new Function("require", "module", "exports", "__T", src))(req, mod, mod.exports, T);

var a   = process.argv.slice(2).map(Number),
    res = mod.exports.stgilbert(a[0], a[1], a[2], a[3], a[4], a[5]);

events.forEach(function (e) { console.log(JSON.stringify(e)); });
console.log(JSON.stringify({ ev: "result", status: res.status, stats: res.stats }));
