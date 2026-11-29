// SPDX-License-Identifier: CC0-1.0
//
// design.js
//
// The deterministic construction of notes/provable-design.md, for testing
// the closure lemma by computer. No backtracking: at each box the first
// valid choice (in a fixed priority order) is taken and never revisited. If a
// box has no valid choice, or a child later has none, the run reports
// "stuck" with the box where it happened.
//
// Terms:
//
//   box     {x0, y0, w, h}, cells (x, y)
//   job     a box and its pieces: 1 or 2 paths {a, b} that together must
//           cover the box. One piece is a one-path job, two pieces a two-path
//           job (a k = 2 Zig-Zag Numberlink instance)
//   leaf    a box whose long side is at most LEAF_MAX; solved directly
//   cut     a straight line across the box, splitting it into lo and hi
//   window  the cut positions tried: within WINDOW_FRAC of the side from the
//           middle, nearest the middle first
//
// A choice is valid when every child
//
//   I1  has both sides at least MIN_SIDE and aspect at most MAX_ASPECT,
//   I2  is feasible: one piece, IPS accepts it (ips.js, ported from Lean);
//       two pieces, zzn.decide accepts it (GitHub R2K2ZZN library, not Lean),
//   I4  can be split again (a leaf, or some allowed cut routes its pieces
//       with at most two per side).
//
// Among valid choices the priority is: fewer two-path children, then fewer
// two-path grandchildren that the children's own best cuts cannot avoid,
// then the cut nearest the middle, then the junction cells nearest the ends
// of the cut.
//
// The output path is checked cell by cell (check_path).
//
"use strict";

var ips = require("./ips.js"),
    zzn = require("./vendor/zzn.js"),
    stg = require("../js/stgilbert.js");

var MIN_SIDE    = 4,
    LEAF_MAX    = Number(process.env.LEAF_MAX || 7),
    LOOKAHEAD   = Number(process.env.LOOKAHEAD || 0),
    MAX_ASPECT  = 3,
    LEAF_SOLVER = (process.env.LEAF_SOLVER || "ips"),
    WINDOW_FRAC = 1 / 8,
    JUNC_NEAR   = 3,
    JUNC_ALL    = 24;

//----------------------------------------------------------------------------
// Cells and boxes
//----------------------------------------------------------------------------

function same(a, b)  { return ( (a[0] === b[0]) && (a[1] === b[1]) ); }
function in_box(B, q) {
  return ( (q[0] >= B.x0) && (q[0] < (B.x0 + B.w)) && (q[1] >= B.y0) && (q[1] < (B.y0 + B.h)) );
}
function aspect(B) { return ( Math.max(B.w, B.h) / Math.min(B.w, B.h) ); }
function is_leaf(B) { return (Math.max(B.w, B.h) <= LEAF_MAX); }
function shape_ok(B) { return ( (Math.min(B.w, B.h) >= MIN_SIDE) && (aspect(B) <= MAX_ASPECT) ); }

// Cut B across axis ax (0: a vertical line, splitting x; 1: a horizontal line,
// splitting y) after c cells.
//
function cut_box(B, ax, c) {
  if (ax === 0) {
    return [ { x0: B.x0, y0: B.y0, w: c, h: B.h }, { x0: B.x0 + c, y0: B.y0, w: B.w - c, h: B.h } ];
  }
  return [ { x0: B.x0, y0: B.y0, w: B.w, h: c }, { x0: B.x0, y0: B.y0 + c, w: B.w, h: B.h - c } ];
}

// The allowed cuts of B, in priority order: across the long side first, then
// (if its children keep their shape) across the short side; within each,
// positions nearest the middle first.
//
function cuts_of(B) {
  var out  = [],
      axes = ( (B.w >= B.h) ? [0, 1] : [1, 0] );

  axes.forEach(function (ax, ai) {
    var len = ( (ax === 0) ? B.w : B.h ),
        mid = Math.floor(len / 2),
        r   = Math.max(1, Math.floor(len * WINDOW_FRAC));

    for (var d = 0; d <= r; d++) {
      var cs = ( (d === 0) ? [mid] : [mid - d, mid + d] );
      cs.forEach(function (c) {
        if ( (c < 1) || (c >= len) ) { return; }
        var ch = cut_box(B, ax, c);
        if ( (!shape_ok(ch[0])) || (!shape_ok(ch[1])) ) { return; }
        out.push({ ax: ax, c: c, off: d, ai: ai, kids: ch });
      });
    }
  });
  return out;
}

// Side (0 lo, 1 hi) of cell q for a cut.
//
function side(B, cut, q) {
  return ( (cut.ax === 0) ? ( (q[0] < (B.x0 + cut.c)) ? 0 : 1 ) : ( (q[1] < (B.y0 + cut.c)) ? 0 : 1 ) );
}

// The junction at position z along the cut: [cell in lo, cell in hi].
//
function junction(B, cut, z) {
  if (cut.ax === 0) { return [ [B.x0 + cut.c - 1, B.y0 + z], [B.x0 + cut.c, B.y0 + z] ]; }
  return [ [B.x0 + z, B.y0 + cut.c - 1], [B.x0 + z, B.y0 + cut.c] ];
}

// Junction positions to try along a cut of length S, best first: every one
// for short cuts; for long cuts, those within JUNC_NEAR of the ends, of the
// middle, and of the endpoints' positions along the cut. Ends first.
//
function junction_positions(B, cut, pieces) {
  var S   = ( (cut.ax === 0) ? B.h : B.w ),
      set = {},
      out = [],
      z;

  var add = function (lo, hi) {
    for (z = Math.max(0, lo); z <= Math.min(S - 1, hi); z++) { set[z] = true; }
  };

  if (S <= JUNC_ALL) { add(0, S - 1); }
  else {
    add(0, JUNC_NEAR - 1);
    add(S - JUNC_NEAR, S - 1);
    add(Math.floor(S / 2) - JUNC_NEAR, Math.floor(S / 2) + JUNC_NEAR);
    pieces.forEach(function (p) {
      [p.a, p.b].forEach(function (q) {
        var t = ( (cut.ax === 0) ? (q[1] - B.y0) : (q[0] - B.x0) );
        add(t - JUNC_NEAR, t + JUNC_NEAR);
      });
    });
  }
  for (z in set) { out.push(Number(z)); }
  out.sort(function (m, n) {
    var em = Math.min(m, S - 1 - m), en = Math.min(n, S - 1 - n);
    return ( (em !== en) ? (em - en) : (m - n) );
  });
  return out;
}

//----------------------------------------------------------------------------
// Feasibility (I2) and splittability (I4)
//----------------------------------------------------------------------------

var memo = new Map();

function rc(B, q) { return [q[1] - B.y0, q[0] - B.x0]; }

function feasible(B, pieces) {
  var key = B.w + "," + B.h + "|" + pieces.map(function (p) {
    return (p.a[0] - B.x0) + "," + (p.a[1] - B.y0) + "," + (p.b[0] - B.x0) + "," + (p.b[1] - B.y0);
  }).join("|");
  if (memo.has(key)) { return memo.get(key); }

  var ok;
  if (pieces.length === 1) {
    ok = ips.acceptable(B.w, B.h, [pieces[0].a[0] - B.x0, pieces[0].a[1] - B.y0],
                                  [pieces[0].b[0] - B.x0, pieces[0].b[1] - B.y0]);
  }
  else {
    var e = [pieces[0].a, pieces[0].b, pieces[1].a, pieces[1].b], k;
    ok = true;
    for (var i = 0; i < 4; i++) {
      for (k = i + 1; k < 4; k++) { if (same(e[i], e[k])) { ok = false; } }
    }
    if (ok) {
      ok = zzn.decide(zzn.Instance(B.h, B.w, rc(B, e[0]), rc(B, e[1]), rc(B, e[2]), rc(B, e[3])));
    }
  }
  memo.set(key, ok);
  return ok;
}

// Can some allowed cut route these pieces with at most two per side? A piece
// with ends on both sides crosses once; a piece with both ends on one side
// stays there, except that a side with no piece at all needs one piece to
// detour into it (counted on both sides).
//
function routable(B, cut, pieces) {
  var cnt = [0, 0],
      ss  = pieces.map(function (p) { return [side(B, cut, p.a), side(B, cut, p.b)]; });

  ss.forEach(function (s) {
    if (s[0] !== s[1]) { cnt[0]++; cnt[1]++; }
    else               { cnt[s[0]]++; }
  });
  if (cnt[0] === 0) { cnt[0] = 1; cnt[1]++; }
  if (cnt[1] === 0) { cnt[1] = 1; cnt[0]++; }
  return ( (cnt[0] <= 2) && (cnt[1] <= 2) );
}

function splittable(B, pieces) {
  if (is_leaf(B)) { return true; }
  return cuts_of(B).some(function (cut) { return routable(B, cut, pieces); });
}

// A one-path box whose two ends lie on the same side of every allowed cut:
// its split will need a detour, giving a two-path child.
//
function needs_detour(B, pieces) {
  if ( (pieces.length !== 1) || is_leaf(B) ) { return false; }
  return !cuts_of(B).some(function (cut) {
    return (side(B, cut, pieces[0].a) !== side(B, cut, pieces[0].b));
  });
}

//----------------------------------------------------------------------------
// Choices at one box
//----------------------------------------------------------------------------

// The children of B for a cut and a list of junction positions (one per
// crossing, in the order crossings are needed), or null if they don't fit.
// Each child piece carries {seg, part}: which piece of B it belongs to and
// its order within it.
//
function route(B, cut, pieces, zs) {
  var kids = [ [], [] ],
      used = [],
      zi   = 0;

  var take = function () {
    if (zi >= zs.length) { return null; }
    var j = junction(B, cut, zs[zi++]);
    for (var q = 0; q < used.length; q++) { if (same(used[q], j[0])) { return null; } }
    used.push(j[0]);
    return j;
  };

  var sides = pieces.map(function (p) { return [side(B, cut, p.a), side(B, cut, p.b)]; }),
      empty = [0, 1].filter(function (k) {
        return !sides.some(function (s) { return ( (s[0] === k) || (s[1] === k) ); });
      });

  if (empty.length === 2) { return null; }

  for (var i = 0; i < pieces.length; i++) {
    var p = pieces[i], s = sides[i];

    if (s[0] !== s[1]) {
      var j = take();
      if (j === null) { return null; }
      kids[s[0]].push({ a: p.a, b: j[s[0]], seg: i, part: 0 });
      kids[s[1]].push({ a: j[s[1]], b: p.b, seg: i, part: 1 });
    }
    else if ( (empty.length === 1) && (empty[0] !== s[0]) &&
              (!kids[empty[0]].some(function (x) { return x.detour; })) ) {
      var j1 = take(), j2 = take(), h = s[0], o = 1 - h;
      if ( (j1 === null) || (j2 === null) ) { return null; }
      kids[h].push({ a: p.a, b: j1[h], seg: i, part: 0 });
      kids[o].push({ a: j1[o], b: j2[o], seg: i, part: 1, detour: true });
      kids[h].push({ a: j2[h], b: p.b, seg: i, part: 2 });
    }
    else {
      kids[s[0]].push({ a: p.a, b: p.b, seg: i, part: 0 });
    }
  }

  if ( (kids[0].length === 0) || (kids[1].length === 0) ) { return null; }
  if ( (kids[0].length > 2) || (kids[1].length > 2) )     { return null; }

  // Junction cells must not coincide with a piece's own other end, unless the
  // piece is a single cell (impossible here: boxes have sides >= MIN_SIDE).
  //
  for (var k = 0; k < 2; k++) {
    for (var m = 0; m < kids[k].length; m++) {
      if (same(kids[k][m].a, kids[k][m].b)) { return null; }
    }
  }
  return kids;
}

// How many junctions a cut needs for these pieces.
//
function crossings(B, cut, pieces) {
  var sides = pieces.map(function (p) { return [side(B, cut, p.a), side(B, cut, p.b)]; }),
      n     = 0,
      occ   = [false, false];

  sides.forEach(function (s) { occ[s[0]] = true; occ[s[1]] = true; if (s[0] !== s[1]) { n++; } });
  if ( (!occ[0]) || (!occ[1]) ) { n += 2; }
  return n;
}

// Every candidate choice at B, in priority order (validity not yet checked).
//
function choices(B, pieces) {
  var out = [];

  cuts_of(B).forEach(function (cut) {
    if (!routable(B, cut, pieces)) { return; }

    var n  = crossings(B, cut, pieces),
        zp = junction_positions(B, cut, pieces),
        S  = ( (cut.ax === 0) ? B.h : B.w ),
        rk = function (z) { return Math.min(z, S - 1 - z); };

    var emit = function (zs) {
      var kids = route(B, cut, pieces, zs);
      if (kids === null) { return; }
      out.push({ cut: cut, zs: zs, kids: kids, jr: zs.reduce(function (t, z) { return t + rk(z); }, 0) });
    };

    if      (n === 0) { emit([]); }
    else if (n === 1) { zp.forEach(function (z) { emit([z]); }); }
    else {
      zp.forEach(function (z1) {
        zp.forEach(function (z2) { if (z1 !== z2) { emit([z1, z2]); } });
      });
    }
  });
  return out;
}

// The fewest two-path children any allowed cut of B can give these pieces
// (by the routing counts alone): 0 for a leaf.
//
function next_two(B, pieces) {
  if (is_leaf(B)) { return 0; }
  var best = 3;
  cuts_of(B).forEach(function (cut) {
    var cnt = [0, 0];
    pieces.forEach(function (p) {
      var a = side(B, cut, p.a), b = side(B, cut, p.b);
      if (a !== b) { cnt[0]++; cnt[1]++; } else { cnt[a]++; }
    });
    if (cnt[0] === 0) { cnt[0] = 1; cnt[1]++; }
    if (cnt[1] === 0) { cnt[1] = 1; cnt[0]++; }
    if ( (cnt[0] > 2) || (cnt[1] > 2) ) { return; }
    best = Math.min(best, ( (cnt[0] === 2) ? 1 : 0 ) + ( (cnt[1] === 2) ? 1 : 0 ));
  });
  return best;
}

// Score a valid choice: [two-path children, two-path grandchildren the
// children cannot avoid, cut offset, long-side-first, junction rank]. Lower
// is better.
//
function score(ch) {
  var two = 0, nxt = 0;
  for (var k = 0; k < 2; k++) {
    if (ch.kids[k].length === 2) { two++; }
    nxt += next_two(ch.cut.kids[k], ch.kids[k]);
  }
  return [two, nxt, ch.cut.off, ch.cut.ai, ch.jr];
}

function less(a, b) {
  for (var i = 0; i < a.length; i++) { if (a[i] !== b[i]) { return (a[i] < b[i]); } }
  return false;
}

// With LOOKAHEAD = 0 a child must be feasible and splittable (I2, I4). With
// LOOKAHEAD = n > 0 it must be feasible and either a leaf or have a valid
// choice of its own at lookahead n - 1 (memoized by box shape and the
// pieces' positions within it).
//
var hv_memo = new Map();

function valid(ch, look) {
  for (var k = 0; k < 2; k++) {
    var B = ch.cut.kids[k], P = ch.kids[k];
    if (!feasible(B, P)) { return false; }
    if (look === 0) {
      if (!splittable(B, P)) { return false; }
    }
    else if ( (!is_leaf(B)) && (!has_valid(B, P, look - 1)) ) { return false; }
  }
  return true;
}

function rel_key(B, pieces, look) {
  return look + ":" + B.w + "," + B.h + "|" + pieces.map(function (p) {
    return (p.a[0] - B.x0) + "," + (p.a[1] - B.y0) + "," + (p.b[0] - B.x0) + "," + (p.b[1] - B.y0);
  }).join("|");
}

function has_valid(B, pieces, look) {
  var key = rel_key(B, pieces, look);
  if (hv_memo.has(key)) { return hv_memo.get(key); }
  var r = (best_choice(B, pieces, look) !== null);
  hv_memo.set(key, r);
  return r;
}

// The best valid choice: lowest score. Candidates are scored first (cheap),
// then checked for validity in score order, so the result is the
// lowest-scoring valid one.
//
function best_choice(B, pieces, look) {
  var cs = choices(B, pieces).map(function (ch) { return { ch: ch, sc: score(ch) }; });
  cs.sort(function (m, n) { return ( less(m.sc, n.sc) ? -1 : ( less(n.sc, m.sc) ? 1 : 0 ) ); });
  for (var i = 0; i < cs.length; i++) {
    if (valid(cs[i].ch, look)) { return cs[i].ch; }
  }
  return null;
}

//----------------------------------------------------------------------------
// Leaves
//----------------------------------------------------------------------------

function from_rc(B, p) { return p.map(function (q) { return [q[1] + B.x0, q[0] + B.y0]; }); }

function orient(path, a) { return ( same(path[0], a) ? path : path.slice().reverse() ); }

// One-path leaves: LEAF_SOLVER "ips" uses the IPS construction of the
// R2K2ZZN library (snake-like); "stgilbert" uses the st-Gilbert reference
// (js/stgilbert.js, Gilbert-like). Either output is checked with the whole
// path. Two-path leaves use the library's plug DP.
//
function solve_leaf(B, pieces) {
  if (pieces.length === 1) {
    var a = pieces[0].a, b = pieces[0].b, p;
    if (LEAF_SOLVER === "stgilbert") {
      var r = stg.stgilbert(B.w, B.h, a[0] - B.x0, a[1] - B.y0, b[0] - B.x0, b[1] - B.y0);
      if (r.status !== "ok") { return null; }
      return [ r.path.map(function (q) { return [q[0] + B.x0, q[1] + B.y0]; }) ];
    }
    p = zzn.hamiltonianPath(B.h, B.w, rc(B, a), rc(B, b));
    return ( (p === null) ? null : [ orient(from_rc(B, p), a) ] );
  }
  var r = zzn.solvePaths(B.h, B.w, [ [rc(B, pieces[0].a), 0], [rc(B, pieces[0].b), 0],
                                     [rc(B, pieces[1].a), 1], [rc(B, pieces[1].b), 1] ]);
  if (r === null) { return null; }
  return [ orient(from_rc(B, r[0]), pieces[0].a), orient(from_rc(B, r[1]), pieces[1].a) ];
}

//----------------------------------------------------------------------------
// Recursion
//----------------------------------------------------------------------------

// Solve one job. Returns the path of each piece, or throws {stuck: ...}.
// stats.tree collects one record per box: depth, box, piece count.
//
function solve_job(B, pieces, depth, stats) {
  var rec = { d: depth, B: B, k: pieces.length,
              pieces: pieces.map(function (p) { return { a: p.a, b: p.b }; }) };
  stats.tree.push(rec);

  if (is_leaf(B)) {
    var lp = solve_leaf(B, pieces);
    if (lp === null) { throw { stuck: "leaf solver failed", B: B, pieces: pieces }; }
    stats.leaves++;
    return lp;
  }

  var ch = best_choice(B, pieces, LOOKAHEAD);
  if (ch === null) { throw { stuck: "no valid choice", B: B, pieces: pieces }; }
  rec.cut = { ax: ch.cut.ax, c: ch.cut.c, off: ch.cut.off, zs: ch.zs, score: score(ch) };

  var parts = pieces.map(function () { return []; });
  for (var k = 0; k < 2; k++) {
    var kb = ch.cut.kids[k],
        kp = ch.kids[k],
        r  = solve_job(kb, kp.map(function (x) { return { a: x.a, b: x.b }; }), depth + 1, stats);
    kp.forEach(function (x, m) { parts[x.seg].push({ part: x.part, path: r[m] }); });
  }

  return parts.map(function (ps) {
    ps.sort(function (m, n) { return (m.part - n.part); });
    return ps.reduce(function (acc, x) { return acc.concat(x.path); }, []);
  });
}

// Check a path: starts at s, ends at t, every cell of the w x h grid once,
// unit steps.
//
function check_path(w, h, s, t, P) {
  if (P.length !== (w * h))                      { return "length " + P.length; }
  if ( (!same(P[0], s)) || (!same(P[P.length - 1], t)) ) { return "wrong ends"; }
  var seen = new Uint8Array(w * h);
  for (var i = 0; i < P.length; i++) {
    var x = P[i][0], y = P[i][1];
    if ( (x < 0) || (x >= w) || (y < 0) || (y >= h) ) { return "outside"; }
    if (seen[(y * w) + x]) { return "repeat"; }
    seen[(y * w) + x] = 1;
    if ( (i > 0) && ((Math.abs(x - P[i - 1][0]) + Math.abs(y - P[i - 1][1])) !== 1) ) { return "jump at " + i; }
  }
  return null;
}

function construct(w, h, s, t) {
  var B     = { x0: 0, y0: 0, w: w, h: h },
      stats = { tree: [], leaves: 0 };

  if (!ips.acceptable(w, h, s, t)) { return { status: "rejected" }; }
  try {
    var P   = solve_job(B, [{ a: s, b: t }], 0, stats)[0],
        bad = check_path(w, h, s, t, P);
    if (bad !== null) { return { status: "invalid", reason: bad, stats: stats }; }
    return { status: "ok", path: P, stats: stats };
  }
  catch (e) {
    if (e && e.stuck) { return { status: "stuck", reason: e.stuck, at: e, stats: stats }; }
    throw e;
  }
}

// The first n candidate choices at a box in priority order, each with its
// score and the first check it fails (null if valid). For figures.
//
function explain_choices(B, pieces, look, n) {
  var cs = choices(B, pieces).map(function (ch) { return { ch: ch, sc: score(ch) }; }),
      out = [];
  cs.sort(function (m, q) { return ( less(m.sc, q.sc) ? -1 : ( less(q.sc, m.sc) ? 1 : 0 ) ); });
  for (var i = 0; (i < cs.length) && (out.length < n); i++) {
    var ch = cs[i].ch, why = null;
    for (var k = 0; (k < 2) && (why === null); k++) {
      var kb = ch.cut.kids[k], kp = ch.kids[k];
      if      (!feasible(kb, kp)) { why = { child: k, check: ( (kp.length === 1) ? "IPS" : "ZZN" ) }; }
      else if ( (look > 0) && (!is_leaf(kb)) && (!has_valid(kb, kp, look - 1)) ) { why = { child: k, check: "lookahead" }; }
      else if ( (look === 0) && (!splittable(kb, kp)) ) { why = { child: k, check: "splittable" }; }
    }
    out.push({ cut: { ax: ch.cut.ax, c: ch.cut.c, off: ch.cut.off }, zs: ch.zs, kids: ch.kids,
               boxes: ch.cut.kids, score: cs[i].sc, why: why });
  }
  return out;
}

module.exports = { construct: construct, explain_choices: explain_choices, check_path: check_path, memo: memo,
                   params: { MIN_SIDE: MIN_SIDE, LEAF_MAX: LEAF_MAX, LOOKAHEAD: LOOKAHEAD, LEAF_SOLVER: LEAF_SOLVER, MAX_ASPECT: MAX_ASPECT,
                             WINDOW_FRAC: WINDOW_FRAC, JUNC_NEAR: JUNC_NEAR, JUNC_ALL: JUNC_ALL } };
