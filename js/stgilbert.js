// SPDX-License-Identifier: CC0-1.0
//
// stgilbert.js
//
// Reference implementation of the st-Gilbert curve: a generalized Hilbert
// ("Gilbert") curve on a w x h rectangle from any cell s to any cell t.
//
// The path visits every cell once. Its steps are orthogonal, except for
// exactly one diagonal step when s and t are not color compatible
// (checkerboard coloring: an even rectangle needs endpoints of different
// colors, an odd one needs both on the corner color). When s and t are the
// two corners of one edge, the path is the Gilbert curve
// (https://github.com/jakubcerveny/gilbert).
//
// The construction (GilbertPath) is the one described in
// ArbitraryEndpointGilbert2D-Paper. Terms used below:
//
//   box        an axis-aligned rectangle of cells {x0, y0, w, h}
//   frame      an orientation of a box: an origin corner p, a major
//              direction a and a minor direction b. Local cell (u,v) is
//              p + u*a + v*b. The frame's canonical endpoints are (0,0) and
//              (w-1,0), where the Gilbert curve in that frame starts and ends
//   template   a cut of a box into pieces, in a frame. Kind 2 cuts the major
//              side in two (pieces L, R). Kind 3 halves the minor side and
//              halves the lower half again (pieces A lower-first, B upper,
//              C lower-second). The Gilbert curve uses kind 2 when the major
//              side is more than 3/2 of the minor side, kind 3 otherwise
//   schedule   the order in which the pieces are visited: the piece holding
//              s first, the piece holding t last
//   junction   a pair of adjacent cells, one on each side of the cut between
//              two consecutive pieces. They become virtual endpoints: the
//              exit of one piece and the entry of the next
//   plan       a schedule plus one junction per consecutive pair of pieces
//   loop       a schedule for s and t in the same piece: leave that piece,
//              cover the others, come back. That piece then holds two path
//              segments (a two-segment piece)
//
// Search order at each box (Algorithm 1 of the paper):
//
//   1. the best frame (canonical endpoints nearest s and t), each piece
//      visited once: its Gilbert template, the other template kind, then
//      moved cuts of both, nearest the original cut first,
//   2. loops in the best frame's Gilbert template, the two-segment piece
//      split by a straight cut into two one-path boxes, solved recursively,
//   3. the other seven frames, as in 1.
//
//   Steps 1-3 run twice: first strictly, rejecting any plan whose output has
//   a straight run longer than MAX_RUN (the Gilbert curve's own maximum),
//   then without that limit. Only then come the non-recursive solvers:
//
//   4. loops whose two-segment piece is solved by the two-color Zig-Zag
//      Numberlink (ZZN) solver: first skipping thin pieces that a ZZN
//      catalogue entry rejects, then exactly (see zzn_two_piece),
//   5. the 3 x (odd) strip construction (Lemma "strip3" of the paper),
//   6. exact solvers from the ZZN library: the IPS construction for an
//      orthogonal path (any size), or for a path with one diagonal step
//      p-q, the ZZN solver on the two paths s-p and q-t.
//
// If the search of the whole rectangle fails (or runs out of budget), the
// exact solvers of step 6 are run on the whole rectangle, without the size
// limit used inside the recursion. The result then reports
// stats.fallback = true.
//
// Coordinates are (x, y) with 0 <= x < w, 0 <= y < h. "Counterclockwise" is
// taken with x pointing right and y pointing up. Set CCW_SIGN to -1 for
// screen coordinates (y pointing down).
//
// Usage:
//
//   node stgilbert.js w h sx sy tx ty      prints the path, one "x y" per line
//
// or, as a module:
//
//   var stg = require("./stgilbert.js");
//   var res = stg.stgilbert(w, h, sx, sy, tx, ty);
//   // res.status: "ok" | "infeasible" | "error"
//   // res.x, res.y: Int32Array coordinates of the path       (when "ok")
//   // res.path:     [[x,y], ...], built on first access      (when "ok")
//   // res.reason:   explanation                              (otherwise)
//   // res.stats:    work counters and which solvers were used
//
// zzn.js (the two-color Zig-Zag Numberlink library, lib/js of r2k2zzn) must
// be alongside.
//
"use strict";

var zzn = require("./zzn.js");

// CCW_SIGN         orientation convention for "counterclockwise" (see above)
// MAX_RUN          longest straight run allowed in the strict round; the
//                  Gilbert curve's own maximum
// MOVED_CUTS       how many moved cuts of each template kind to try
// STRICT_TRIES     solved plans the strict round may reject in one box
//                  before giving up on that box
// STRICT_BUDGET    calls after which the strict round is skipped, plus ...
// STRICT_PER_CELL  ... this many per cell of the rectangle
// LOCAL_BUDGET     calls one box's recursive search (steps 1-3) may use,
//                  plus ...
// LOCAL_PER_CELL   ... this many per cell of the box (within its parent's)
// CALL_BUDGET      cap on all calls, plus ...
// CALLS_PER_CELL   ... this many per cell of the rectangle
// ZZN_BUDGET       cap on ZZN solver calls for two-segment pieces
// DIAG_MAX_AREA    inside the recursion, the exact solver with a diagonal
//                  step runs only on boxes of at most this area ...
// DIAG_NARROW      ... or with a short side of at most this
//
var CCW_SIGN        = 1,
    MAX_RUN         = 6,
    MOVED_CUTS      = 16,
    STRICT_TRIES    = 32,
    STRICT_BUDGET   = 20000,
    STRICT_PER_CELL = 50,
    LOCAL_BUDGET    = 2000,
    LOCAL_PER_CELL  = 100,
    CALL_BUDGET     = 4000000,
    CALLS_PER_CELL  = 4,
    ZZN_BUDGET      = 1000,
    DIAG_MAX_AREA   = 144,
    DIAG_NARROW     = 8;

//----------------------------------------------------------------------------
// Cells, boxes and frames
//----------------------------------------------------------------------------

function mkpt(x, y) { return { x: x, y: y }; }

function same_pt(a, b) { return ( (a.x === b.x) && (a.y === b.y) ); }

function in_box(B, q) {
  return ( (q.x >= B.x0) && (q.x < (B.x0 + B.w)) &&
           (q.y >= B.y0) && (q.y < (B.y0 + B.h)) );
}

function box_center(B) { return mkpt(B.x0 + ((B.w - 1) / 2), B.y0 + ((B.h - 1) / 2)); }

function frame_pt(F, u, v) {
  return mkpt(F.px + (u * F.ax) + (v * F.bx), F.py + (u * F.ay) + (v * F.by));
}

function frame_uv(F, q) {
  var dx = q.x - F.px,
      dy = q.y - F.py;
  return { u: ((dx * F.ax) + (dy * F.ay)), v: ((dx * F.bx) + (dy * F.by)) };
}

// The box covered by the local rectangle [u0, u0+w) x [v0, v0+h) of frame F.
//
function local_box(F, u0, v0, w, h) {
  var p = frame_pt(F, u0, v0),
      q = frame_pt(F, u0 + w - 1, v0 + h - 1);
  return { x0: Math.min(p.x, q.x), y0: Math.min(p.y, q.y),
           w:  (Math.abs(p.x - q.x) + 1), h: (Math.abs(p.y - q.y) + 1) };
}

// The eight frames of a box: each corner, with the major direction along
// either of its two edges. Frames with the major direction along the longer
// side come first, as in the Gilbert curve's top-level call.
//
function box_frames(B) {
  var x1  = B.x0 + B.w - 1,
      y1  = B.y0 + B.h - 1,
      cs  = [[B.x0, B.y0], [x1, B.y0], [B.x0, y1], [x1, y1]],
      lng = [],
      sht = [];

  for (var i = 0; i < 4; i++) {
    var cx = cs[i][0],
        cy = cs[i][1],
        ix = ( (cx === B.x0) ? 1 : -1 ),
        iy = ( (cy === B.y0) ? 1 : -1 ),
        fx = { px: cx, py: cy, ax: ix, ay: 0, bx: 0, by: iy, w: B.w, h: B.h },
        fy = { px: cx, py: cy, ax: 0, ay: iy, bx: ix, by: 0, w: B.h, h: B.w };

    if (B.w >= B.h) { lng.push(fx); sht.push(fy); }
    else            { lng.push(fy); sht.push(fx); }
  }
  return lng.concat(sht);
}

// The frames of B ordered by the Manhattan distance from s to the frame's
// origin plus the distance from t to its canonical end, ties in box_frames
// order. When s and t are the corners of one edge, the first is the frame
// the Gilbert curve uses from s to t.
//
function frames_by_score(B, s, t) {
  var fr = box_frames(B).map(function (F, i) {
    var e = frame_pt(F, F.w - 1, 0);
    return { F: F, i: i,
             d: ( Math.abs(s.x - F.px) + Math.abs(s.y - F.py) +
                  Math.abs(t.x - e.x)  + Math.abs(t.y - e.y) ) };
  });

  fr.sort(function (a, b) { return ( (a.d !== b.d) ? (a.d - b.d) : (a.i - b.i) ); });
  return fr.map(function (o) { return o.F; });
}

//----------------------------------------------------------------------------
// Colors and feasibility
//----------------------------------------------------------------------------

// Checkerboard color compatibility of s and t in box B: the condition for an
// orthogonal path from s to t covering B to be possible at all.
//
function compatible(B, s, t) {
  var cs = ((s.x + s.y) & 1),
      ct = ((t.x + t.y) & 1),
      cc = ((B.x0 + B.y0) & 1);

  if (((B.w * B.h) % 2) === 0) { return (cs !== ct); }
  return ( (cs === cc) && (ct === cc) );
}

// Excess (corner-colored cells minus the others) of an orthogonal path from
// a to b in box B. An orthogonal path alternates colors, so the excess is +1
// if both ends have the corner color, -1 if neither does, and 0 otherwise.
//
function path_excess(B, a, b) {
  var cc = ((B.x0 + B.y0) & 1),
      ca = ((a.x + a.y) & 1),
      cb = ((b.x + b.y) & 1);

  if (ca !== cb) { return 0; }
  return ( (ca === cc) ? 1 : -1 );
}

// Can B have a path s-t with exactly one diagonal step, by the color count?
// Cutting the path at its diagonal step leaves two orthogonal paths whose
// excesses add up to B's (1 if B is odd, else 0). In an odd box that is
// impossible when both s and t are off the corner color.
//
function diag_count_ok(B, s, t) {
  var cc = ((B.x0 + B.y0) & 1);

  if (((B.w * B.h) % 2) === 0) { return true; }
  return ( (((s.x + s.y) & 1) === cc) || (((t.x + t.y) & 1) === cc) );
}

// Cell q of box B as a ZZN library cell, [row, col] local to B.
//
function rc(B, q) { return [q.y - B.y0, q.x - B.x0]; }

// IPS acceptability: does B have an orthogonal Hamiltonian path s-t?
//
function ips_ok(B, s, t) { return zzn.acceptable(B.h, B.w, rc(B, s), rc(B, t)); }

//----------------------------------------------------------------------------
// Templates
//----------------------------------------------------------------------------

// Half of a side of length len in direction dir, rounded the way the Gilbert
// curve's floor division of a signed vector rounds it (up for a negative
// direction).
//
function half(len, dir) { return ( (dir < 0) ? Math.ceil(len / 2) : Math.floor(len / 2) ); }

// A template of the given kind in frame F, cut at w2 (and h2 for kind 3).
//
function template_at(F, kind, w2, h2) {
  var w = F.w,
      h = F.h;

  if (kind === 2) {
    return { kind: 2, w2: w2, h2: 0,
             boxes: [ local_box(F, 0, 0, w2, h), local_box(F, w2, 0, w - w2, h) ] };
  }
  return { kind: 3, w2: w2, h2: h2,
           boxes: [ local_box(F, 0, 0, w2, h2),
                    local_box(F, 0, h2, w, h - h2),
                    local_box(F, w2, 0, w - w2, h2) ] };
}

// The Gilbert template for frame F, with the Gilbert curve's cut arithmetic:
// halves rounded as in half(), and an odd half increased by one so the
// pieces stay parity friendly.
//
function gilbert_template(F) {
  var w  = F.w,
      h  = F.h,
      w2 = half(w, F.ax + F.ay),
      h2 = half(h, F.bx + F.by),
      T;

  if ((2 * w) > (3 * h)) {
    if ( ((w2 % 2) === 1) && (w > 2) ) { w2++; }
    T = template_at(F, 2, w2, 0);
  }
  else {
    if ( ((h2 % 2) === 1) && (h > 2) ) { h2++; }
    T = template_at(F, 3, w2, h2);
  }
  T.gilbert = true;
  return T;
}

// The template of the other kind for frame F, cut at the midpoints, or null
// if a piece would be empty.
//
function flipped_template(F, base) {
  var w2 = half(F.w, F.ax + F.ay),
      h2 = half(F.h, F.bx + F.by);

  if (base.kind === 3) {
    if ( (w2 < 1) || (w2 >= F.w) ) { return null; }
    return template_at(F, 2, w2, 0);
  }
  if ( (h2 < 1) || (h2 >= F.h) || (w2 < 1) || (w2 >= F.w) ) { return null; }
  return template_at(F, 3, w2, h2);
}

// Moved cuts: templates of the same kind as base with the cut(s) shifted,
// only where s and t land in different pieces, nearest the original cut
// first, at most MOVED_CUTS of them (the original cut excluded).
//
function moved_templates(F, base, s, t) {
  var ls   = frame_uv(F, s),
      lt   = frame_uv(F, t),
      cand = [],
      w2, h2, d, dh, q;

  var part = function (l, w2, h2) { return ( (l.v >= h2) ? 1 : ( (l.u < w2) ? 0 : 2 ) ); };

  if (base.kind === 2) {
    for (w2 = 1; w2 < F.w; w2++) {
      if ((ls.u < w2) === (lt.u < w2)) { continue; }
      if (w2 === base.w2)               { continue; }
      cand.push({ d: Math.abs(w2 - base.w2), w2: w2, h2: 0 });
    }
  }
  else {

    // Rings of increasing distance from the original cut, stopping once a
    // ring completes MOVED_CUTS candidates. This gives the same result as
    // sorting every cut, at a cost that doesn't grow with the box.
    //
    for (d = 1; (d <= (F.w + F.h)) && (cand.length < MOVED_CUTS); d++) {
      for (dh = -d; dh <= d; dh++) {
        var rest = d - Math.abs(dh),
            dws  = ( (rest === 0) ? [0] : [-rest, rest] );

        h2 = base.h2 + dh;
        if ( (h2 < 1) || (h2 >= F.h) ) { continue; }

        for (q = 0; q < dws.length; q++) {
          w2 = base.w2 + dws[q];
          if ( (w2 < 1) || (w2 >= F.w) )             { continue; }
          if (part(ls, w2, h2) === part(lt, w2, h2)) { continue; }
          cand.push({ d: d, w2: w2, h2: h2 });
        }
      }
    }
  }

  cand.sort(function (a, b) {
    return ( (a.d !== b.d) ? (a.d - b.d) : ((a.h2 - b.h2) || (a.w2 - b.w2)) );
  });
  return cand.slice(0, MOVED_CUTS).map(function (c) { return template_at(F, base.kind, c.w2, c.h2); });
}

//----------------------------------------------------------------------------
// Junctions and schedules
//----------------------------------------------------------------------------

// Rank of junction (x, y) between pieces ia and ib, 0 best: the distance
// along the cut from where the Gilbert curve puts its junction. For kind 2
// that is either end of the cut (ties to v = 0, the canonical edge). For
// kind 3 it is the end of each cut away from the point where the three
// pieces meet. Returns [rank, tie].
//
function junction_rank(F, tmpl, ia, ib, x, y) {
  var lx = frame_uv(F, x),
      ly = frame_uv(F, y),
      lo = Math.min(ia, ib),
      hi = Math.max(ia, ib);

  if (tmpl.kind === 2) {
    var rx = Math.min(lx.v, F.h - 1 - lx.v),
        ry = Math.min(ly.v, F.h - 1 - ly.v);
    return [ Math.min(rx, ry), Math.min(lx.v, ly.v) ];
  }
  if ( (lo === 0) && (hi === 1) ) { return [ Math.min(lx.u, ly.u), 0 ]; }
  if ( (lo === 1) && (hi === 2) ) { return [ Math.min(F.w - 1 - lx.u, F.w - 1 - ly.u), 0 ]; }
  return [ Math.min(lx.v, ly.v), 0 ];
}

// All junctions from piece ia to piece ib, bucketed by rank: a cell x of
// piece ia and a cell y of piece ib, orthogonally adjacent, or diagonally
// adjacent when the path's diagonal step may go there. Only the boundary
// cells of piece ia are scanned.
//
function junctions(F, tmpl, ia, ib, allow_diag) {
  var X       = tmpl.boxes[ia],
      Y       = tmpl.boxes[ib],
      x1      = X.x0 + X.w - 1,
      y1      = X.y0 + X.h - 1,
      buckets = [];

  for (var yy = X.y0; yy <= y1; yy++) {
    var edge_row = ( (yy === X.y0) || (yy === y1) ),
        step     = ( edge_row ? 1 : Math.max(1, X.w - 1) );

    for (var xx = X.x0; xx <= x1; xx += step) {
      for (var dy = -1; dy <= 1; dy++) {
        for (var dx = -1; dx <= 1; dx++) {
          var dg = ( (dx !== 0) && (dy !== 0) );

          if ( (dx === 0) && (dy === 0) ) { continue; }
          if ( dg && (!allow_diag) )      { continue; }

          var p = mkpt(xx, yy),
              q = mkpt(xx + dx, yy + dy);
          if (!in_box(Y, q)) { continue; }

          var rk = junction_rank(F, tmpl, ia, ib, p, q);
          while (buckets.length <= rk[0]) { buckets.push([]); }
          buckets[rk[0]].push({ x: p, y: q, diag: dg, tie: rk[1], rank: rk[0] });
        }
      }
    }
  }

  buckets.forEach(function (b) { b.sort(function (m, n) { return (m.tie - n.tie); }); });
  return buckets;
}

// Schedules: lists of piece indices, s's piece (is) first and t's piece
// (it) last. If is = it, the schedule is a loop starting and ending there;
// kind 3 then has two loops, one in each direction.
//
function schedules(tmpl, is, it) {
  if (tmpl.kind === 2) { return [ ( (is !== it) ? [is, it] : [is, 1 - is, is] ) ]; }
  if (is !== it)       { return [ [is, 3 - is - it, it] ]; }

  var o = [0, 1, 2].filter(function (i) { return (i !== is); });
  return [ [is, o[0], o[1], is], [is, o[1], o[0], is] ];
}

// Is a loop counterclockwise? Taken from the signed area of a polygon: for
// kind 3, the centers of the three pieces in schedule order; for kind 2, the
// exit junction (c0), the other piece, the re-entry junction (cL) and the
// two-segment piece.
//
function loop_is_ccw(tmpl, sched, c0, cL) {
  var poly = [],
      area = 0,
      mid  = function (c) { return mkpt((c.x.x + c.y.x) / 2, (c.x.y + c.y.y) / 2); };

  if (tmpl.kind === 3) {
    for (var j = 0; j < 3; j++) { poly.push(box_center(tmpl.boxes[sched[j]])); }
  }
  else {
    poly = [ mid(c0), box_center(tmpl.boxes[sched[1]]), mid(cL), box_center(tmpl.boxes[sched[0]]) ];
  }

  for (var i = 0; i < poly.length; i++) {
    var a = poly[i],
        b = poly[(i + 1) % poly.length];
    area += (a.x * b.y) - (b.x * a.y);
  }
  return ((CCW_SIGN * area) > 0);
}

//----------------------------------------------------------------------------
// Output buffer
//----------------------------------------------------------------------------
//
// The path under construction is kept in ctx.ox, ctx.oy, appended to as
// pieces are solved and truncated back when an attempt fails.
//

function out_push(ctx, x, y) {
  ctx.ox.push(x);
  ctx.oy.push(y);
}

function out_reset(ctx, n) {
  ctx.ox.length = n;
  ctx.oy.length = n;
}

// Append a ZZN library path ([row, col] cells local to box B).
//
function out_push_rc(ctx, B, p) {
  for (var i = 0; i < p.length; i++) { out_push(ctx, p[i][1] + B.x0, p[i][0] + B.y0); }
}

// Longest straight run, in cells, of the output from index start on.
//
function longest_run(ctx, start) {
  var X    = ctx.ox,
      Y    = ctx.oy,
      best = ( (X.length > start) ? 1 : 0 ),
      run  = 1;

  for (var i = start + 1; i < X.length; i++) {
    var ok = ( (i >= (start + 2)) &&
               ((X[i] - X[i - 1]) === (X[i - 1] - X[i - 2])) &&
               ((Y[i] - Y[i - 1]) === (Y[i - 1] - Y[i - 2])) );
    run  = ( ok ? (run + 1) : 2 );
    best = Math.max(best, run);
  }
  return best;
}

//----------------------------------------------------------------------------
// Plans
//----------------------------------------------------------------------------
//
// plan_shape checks a plan cheaply and works out where its diagonal step, if
// any, goes. plan_solve then solves its pieces.
//

// The longest straight run a one-path piece is likely to force, from its
// shape alone. A 1-wide piece is a single line. In a 2- or 3-wide piece, the
// part beyond both endpoints along its length is covered out and back, which
// runs its whole length (proved for 2 wide, Lemma "forced hairpins"; observed
// for 3 wide).
//
function forced_run(B, a, b) {
  var L = Math.max(B.w, B.h),
      pa, pb;

  if (Math.min(B.w, B.h) === 1) { return L; }
  if (Math.min(B.w, B.h) > 3)   { return 0; }

  pa = ( (B.w >= B.h) ? (a.x - B.x0) : (a.y - B.y0) );
  pb = ( (B.w >= B.h) ? (b.x - B.x0) : (b.y - B.y0) );
  return ( Math.max(Math.min(pa, pb), L - 1 - Math.max(pa, pb)) + 1 );
}

// The pieces of a plan with their (virtual) endpoints, or null if the plan
// is ruled out: a one-segment piece that is not IPS acceptable, or a number
// of diagonal steps other than the one required. A piece whose endpoints
// aren't color compatible takes the diagonal step itself. Returns
// { segs, loop, pref, forced }, where pref is how late in the schedule the
// diagonal step goes and forced the largest forced_run of a piece.
//
function plan_shape(tmpl, sched, jn, s, t, need_diag) {
  var k     = jn.length,
      loop  = (sched[0] === sched[k]),
      segs  = [],
      ndiag = 0,
      pref  = 0,
      frc   = 0;

  for (var j = 0; j < k; j++) {
    if (jn[j].diag) { ndiag++; pref = (2 * j) + 1; }
  }

  for (var i = 0; i <= k; i++) {
    var B = tmpl.boxes[sched[i]],
        a = ( (i === 0) ? s : jn[i - 1].y ),
        b = ( (i === k) ? t : jn[i].x );

    segs.push({ box: B, a: a, b: b });
    if ( loop && ((i === 0) || (i === k)) ) { continue; }

    if (same_pt(a, b)) {
      if ((B.w * B.h) !== 1) { return null; }
      continue;
    }
    if (compatible(B, a, b)) {
      if (!ips_ok(B, a, b)) { return null; }
    }
    else {
      ndiag++;
      pref = 2 * i;
    }
    frc = Math.max(frc, forced_run(B, a, b));
  }

  if (ndiag !== ( need_diag ? 1 : 0 )) { return null; }
  return { segs: segs, loop: loop, pref: pref, forced: frc };
}

// Shape a plan and, if it isn't ruled out, add it to plans. The Gilbert
// curve's own plan (Gilbert template, canonical endpoints, every junction at
// rank 0) is exempt from the strict round.
//
function shape_into(plans, tmpl, sc, jn, s, t, need_diag, zzn_use, strict) {
  var sh = plan_shape(tmpl, sc, jn, s, t, need_diag);
  if (sh === null) { return; }

  var own = ( (tmpl.gilbert === true) && (tmpl.canonical === true) &&
              jn.every(function (c) { return (c.rank === 0); }) );
  if ( strict && (!own) && (sh.forced > MAX_RUN) ) { return; }

  sh.own       = own;
  sh.ties      = jn.map(function (c) { return c.tie; });
  sh.zzn_use = zzn_use;
  sh.strict    = strict;
  plans.push(sh);
}

// Solve a plan: the two-segment piece first (if any), then each one-segment
// piece by the recursion. Appends the whole path and returns true, or
// returns false having appended nothing.
//
function plan_solve(ctx, shape) {
  var segs  = shape.segs,
      k     = segs.length - 1,
      start = ctx.ox.length,
      zp    = null;

  ctx.calls++;
  if (ctx.calls > ctx.call_limit) { ctx.budget_hit = true; return false; }

  if (shape.loop) {
    zp = solve_two_piece(ctx, segs[0].box, segs[0].a, segs[0].b, segs[k].a, segs[k].b,
                         shape.zzn_use, shape.strict);
    if (zp === null) { return false; }
  }

  for (var i = 0; i <= k; i++) {
    if ( shape.loop && ((i === 0) || (i === k)) ) {
      var f = zp[ (i === 0) ? 0 : 1 ];
      for (var q = 0; q < f.length; q += 2) { out_push(ctx, f[q], f[q + 1]); }
      continue;
    }
    if (!gen(ctx, segs[i].box, segs[i].a, segs[i].b)) {
      out_reset(ctx, start);
      return false;
    }
  }

  // Strict round: reject the plan if what it produced, its sub-pieces
  // included, has a straight run longer than MAX_RUN. A shape estimate isn't
  // enough, since a harmless-looking plan can hand a sub-piece endpoints
  // that force a long run.
  //
  if ( shape.strict && (!shape.own) && (longest_run(ctx, start) > MAX_RUN) ) {
    out_reset(ctx, start);
    ctx.strict_left--;
    return false;
  }
  return true;
}

// Try shaped plans in order: the diagonal step as late as possible, then
// junction tie order. Returns true if one solved.
//
function try_plans(ctx, plans) {
  plans.sort(function (m, n) {
    if (m.pref !== n.pref) { return (n.pref - m.pref); }
    for (var q = 0; q < m.ties.length; q++) {
      if (m.ties[q] !== n.ties[q]) { return (m.ties[q] - n.ties[q]); }
    }
    return 0;
  });

  for (var i = 0; i < plans.length; i++) {
    if ( plans[i].strict &&
         ( (ctx.strict_left <= 0) || (ctx.calls > ctx.strict_limit) ) ) {
      return false;
    }
    if (ctx.calls > ctx.local_limit) { return false; }
    if (plan_solve(ctx, plans[i]))   { return true; }
    if (ctx.budget_hit)              { return false; }
  }
  return false;
}

// Every tuple of one rank per junction (rank j at most maxr[j]) summing to
// sum.
//
function rank_tuples(maxr, sum) {
  var out = [],
      cur = [];

  var rec = function (j, left) {
    if (j === (maxr.length - 1)) {
      if (left <= maxr[j]) { out.push(cur.concat([left])); }
      return;
    }
    for (var r = 0; (r <= maxr[j]) && (r <= left); r++) {
      cur.push(r);
      rec(j + 1, left - r);
      cur.pop();
    }
  };

  rec(0, sum);
  return out;
}

// Plans of a schedule that visits each piece once, by increasing total
// junction rank. For canonical endpoints the first is the Gilbert curve's
// own plan.
//
function try_line(ctx, tmpl, sc, J, s, t, need_diag, strict) {
  var maxr = J.map(function (b) { return (b.length - 1); }),
      top  = maxr.reduce(function (m, n) { return (m + n); }, 0);

  for (var sum = 0; sum <= top; sum++) {
    var plans = [];

    rank_tuples(maxr, sum).forEach(function (tu) {
      var combos = [[]];

      tu.forEach(function (r, j) {
        var nxt = [];
        combos.forEach(function (c) {
          J[j][r].forEach(function (cand) { nxt.push(c.concat([cand])); });
        });
        combos = nxt;
      });
      combos.forEach(function (jn) {
        shape_into(plans, tmpl, sc, jn, s, t, need_diag, ZZN_NONE, strict);
      });
    });

    if (try_plans(ctx, plans)) { return true; }
    if (ctx.budget_hit)        { return false; }
  }
  return false;
}

// Plans of a loop schedule in one direction (want_ccw). The exit (c0) and
// re-entry (cL) junctions of the two-segment piece are chosen first, by
// total rank, then the middle junction (kind 3).
//
function try_loop(ctx, tmpl, sc, J, s, t, need_diag, want_ccw, zzn_use, strict) {
  var k  = J.length,
      X  = tmpl.boxes[sc[0]],
      J0 = J[0],
      JL = J[k - 1],
      JM = ( (k === 3) ? J[1] : null ),
      m0 = J0.length - 1,
      mL = JL.length - 1;

  // For kind 3 the schedule alone fixes the direction.
  //
  if ( (tmpl.kind === 3) && (loop_is_ccw(tmpl, sc, null, null) !== want_ccw) ) { return false; }

  for (var sum = 0; sum <= (m0 + mL); sum++) {
    for (var r0 = Math.max(0, sum - mL); r0 <= Math.min(sum, m0); r0++) {
      var A0 = J0[r0],
          AL = JL[sum - r0];

      for (var i = 0; i < A0.length; i++) {
        for (var j = 0; j < AL.length; j++) {
          var c0 = A0[i],
              cL = AL[j];

          if ( (tmpl.kind === 2) && (loop_is_ccw(tmpl, sc, c0, cL) !== want_ccw) ) { continue; }
          if (!two_quick(X, s, c0.x, cL.y, t)) { continue; }

          var nmid = ( (JM === null) ? 1 : JM.length );
          for (var mr = 0; mr < nmid; mr++) {
            var plans = [],
                mids  = ( (JM === null) ? [null] : JM[mr] );

            mids.forEach(function (cm) {
              var jn = ( (cm === null) ? [c0, cL] : [c0, cm, cL] );
              shape_into(plans, tmpl, sc, jn, s, t, need_diag, zzn_use, strict);
            });

            if (try_plans(ctx, plans)) { return true; }
            if (ctx.budget_hit)        { return false; }
          }
        }
      }
    }
  }
  return false;
}

// How each mode may use the ZZN solver on a two-segment piece: not at all,
// skipping thin pieces the catalogue rejects, or exactly.
//
var ZZN_NONE  = 0,
    ZZN_CAT   = 1,
    ZZN_EXACT = 2,
    ZZN_USE   = { line: ZZN_NONE, loop_rec: ZZN_NONE, loop_cat: ZZN_CAT, loop_zzn: ZZN_EXACT };

// Try the plans of template tmpl in one mode:
//
//   "line"      schedules that visit each piece once,
//   "loop_rec"  loops, the two-segment piece split by recursion only,
//   "loop_cat"  loops, the two-segment piece may use the ZZN solver, but
//               thin pieces rejected by the ZZN catalogue are skipped,
//   "loop_zzn"  loops, the two-segment piece may use the ZZN solver.
//
// Loops are tried counterclockwise first, then clockwise.
//
function try_template(ctx, F, tmpl, s, t, need_diag, mode, strict) {
  var is   = -1,
      it   = -1,
      want = (mode !== "line");

  for (var i = 0; i < tmpl.boxes.length; i++) {
    if (in_box(tmpl.boxes[i], s)) { is = i; }
    if (in_box(tmpl.boxes[i], t)) { it = i; }
  }

  var scheds = schedules(tmpl, is, it),
      jcache = scheds.map(function (sc) {
        var out = [];
        if ((sc[0] === sc[sc.length - 1]) !== want) { return out; }
        for (var j = 0; j < (sc.length - 1); j++) {
          out.push(junctions(F, tmpl, sc[j], sc[j + 1], need_diag));
        }
        return out;
      });

  for (var pass = 0; pass < 2; pass++) {
    for (var si = 0; si < scheds.length; si++) {
      var sc   = scheds[si],
          J    = jcache[si],
          loop = (sc[0] === sc[sc.length - 1]),
          ok   = false;

      if (loop !== want)                                     { continue; }
      if (J.some(function (b) { return (b.length === 0); })) { continue; }

      if      (loop)       { ok = try_loop(ctx, tmpl, sc, J, s, t, need_diag, (pass === 0), ZZN_USE[mode], strict); }
      else if (pass === 0) { ok = try_line(ctx, tmpl, sc, J, s, t, need_diag, strict); }

      if (ok)             { return true; }
      if (ctx.budget_hit) { return false; }
    }
  }
  return false;
}

//----------------------------------------------------------------------------
// Two-segment pieces
//----------------------------------------------------------------------------
//
// A loop leaves its two-segment piece B with two paths to find, s-xo (s to
// the exit) and xi-t (re-entry to t), that together cover B.
//

// Position of a boundary cell going around box B, or -1 for an interior
// cell (or a box too thin to have an interior).
//
function perim_index(B, q) {
  var x = q.x - B.x0,
      y = q.y - B.y0,
      w = B.w,
      h = B.h;

  if ( (w < 2) || (h < 2) ) { return -1; }
  if (y === 0)              { return x; }
  if (x === (w - 1))        { return (w - 1) + y; }
  if (y === (h - 1))        { return (w - 1) + (h - 1) + (w - 1 - x); }
  if (x === 0)              { return (2 * (w - 1)) + (h - 1) + (h - 1 - y); }
  return -1;
}

// Necessary conditions for the two-segment piece: four distinct endpoints,
// the color count (the two excesses add up to B's), and planarity: if all
// four endpoints are on the boundary, {s, xo} and {xi, t} must not
// interleave around it.
//
function two_quick(B, s, xo, xi, t) {
  var e = [s, xo, xi, t];

  for (var p = 0; p < 4; p++) {
    for (var q = p + 1; q < 4; q++) {
      if (same_pt(e[p], e[q])) { return false; }
    }
  }

  var box_ex = ( (((B.w * B.h) % 2) === 1) ? 1 : 0 );
  if ((path_excess(B, s, xo) + path_excess(B, xi, t)) !== box_ex) { return false; }

  var k = e.map(function (c) { return perim_index(B, c); });
  if (k.every(function (v) { return (v >= 0); })) {
    var lo = Math.min(k[0], k[1]),
        hi = Math.max(k[0], k[1]),
        i2 = ( (k[2] > lo) && (k[2] < hi) ),
        i3 = ( (k[3] > lo) && (k[3] < hi) );
    if (i2 !== i3) { return false; }
  }
  return true;
}

// Solve the two-segment piece by recursion: a straight cut with s and xo on
// one side and xi and t on the other, each side an ordinary one-path box.
// Cuts whose sides force no straight run longer than MAX_RUN come first
// (with strict set, they are the only ones tried). Within that, cuts nearest
// the middle, then the longer side's, then vertical. Memoized. Returns
// [path0, path1], each a flat [x0, y0, x1, y1, ...] list, or null.
//
function rec_two_piece(ctx, B, s, xo, xi, t, strict) {
  var key  = [B.x0, B.y0, B.w, B.h, s.x, s.y, xo.x, xo.y, xi.x, xi.y, t.x, t.y, ( strict ? 1 : 0 )].join(","),
      cuts = [],
      c;

  if (ctx.rmemo.has(key))          { return ctx.rmemo.get(key); }
  if (!two_quick(B, s, xo, xi, t)) { ctx.rmemo.set(key, null); return null; }

  var add = function (vert, c, len, other) {
    var side = function (q) { return ( vert ? (q.x < (B.x0 + c)) : (q.y < (B.y0 + c)) ); };

    if ( (side(s) !== side(xo)) || (side(xi) !== side(t)) || (side(s) === side(xi)) ) { return; }
    cuts.push({ vert: vert, c: c, off: (Math.abs((2 * c) - len) / len), longer: ( (len >= other) ? 0 : 1 ) });
  };

  for (c = 1; c < B.w; c++) { add(true, c, B.w, B.h); }
  for (c = 1; c < B.h; c++) { add(false, c, B.h, B.w); }

  cuts.sort(function (a, b) {
    if (a.off !== b.off)       { return (a.off - b.off); }
    if (a.longer !== b.longer) { return (a.longer - b.longer); }
    if (a.vert !== b.vert)     { return ( a.vert ? -1 : 1 ); }
    return (a.c - b.c);
  });

  for (var pass = 0; pass < ( strict ? 1 : 2 ); pass++) {
    for (var i = 0; i < cuts.length; i++) {
      var cu    = cuts[i],
          P     = ( cu.vert ? { x0: B.x0, y0: B.y0, w: cu.c, h: B.h }
                            : { x0: B.x0, y0: B.y0, w: B.w, h: cu.c } ),
          Q     = ( cu.vert ? { x0: (B.x0 + cu.c), y0: B.y0, w: (B.w - cu.c), h: B.h }
                            : { x0: B.x0, y0: (B.y0 + cu.c), w: B.w, h: (B.h - cu.c) } ),
          start = ctx.ox.length;

      if (!in_box(P, s)) { var tmp = P; P = Q; Q = tmp; }

      var frc = Math.max(forced_run(P, s, xo), forced_run(Q, xi, t));
      if ( (pass === 0) && (frc > MAX_RUN) )  { continue; }
      if ( (pass === 1) && (frc <= MAX_RUN) ) { continue; }

      if ( (!compatible(P, s, xo)) || (!compatible(Q, xi, t)) ) { continue; }
      if ( (!ips_ok(P, s, xo)) || (!ips_ok(Q, xi, t)) )         { continue; }

      if (gen(ctx, P, s, xo)) {
        var mid = ctx.ox.length;

        if (gen(ctx, Q, xi, t)) {
          var f0 = [],
              f1 = [],
              q;

          for (q = start; q < mid; q++)         { f0.push(ctx.ox[q], ctx.oy[q]); }
          for (q = mid; q < ctx.ox.length; q++) { f1.push(ctx.ox[q], ctx.oy[q]); }
          out_reset(ctx, start);
          ctx.rmemo.set(key, [f0, f1]);
          return [f0, f1];
        }
      }
      out_reset(ctx, start);
      if (ctx.budget_hit) { return null; }
    }
  }

  ctx.rmemo.set(key, null);
  return null;
}

// Solve the two-segment piece with the ZZN solver (memoized). Same return
// value as rec_two_piece.
//
// On a thin piece (a side of at most 10) the library decides exactly with a
// plug DP, which is slow to reject: about 0.4 s at 12 x 10. With use =
// ZZN_CAT such a piece is skipped (not memoized) if a catalogue entry fires.
// The catalogue is proved sound only when both sides are at least 11, so
// this is a filter for a first pass, and the exact pass follows it.
//
function zzn_two_piece(ctx, B, s, xo, xi, t, use) {
  var key = [B.x0, B.y0, B.w, B.h, s.x, s.y, xo.x, xo.y, xi.x, xi.y, t.x, t.y].join(","),
      sol, out;

  var flat = function (p) {
    var f = [];
    for (var i = 0; i < p.length; i++) { f.push(p[i][1] + B.x0, p[i][0] + B.y0); }
    return f;
  };

  if (ctx.zmemo.has(key)) { return ctx.zmemo.get(key); }

  if ( (use === ZZN_CAT) &&
       (Math.min(B.w, B.h) <= 10) &&
       (zzn.fires(B.h, B.w, rc(B, s), rc(B, xo), rc(B, xi), rc(B, t)) !== null) ) {
    return null;
  }

  ctx.zzn_calls++;
  if (ctx.zzn_calls > ZZN_BUDGET) { ctx.budget_hit = true; return null; }

  sol = zzn.optimized.solve(zzn.Instance(B.h, B.w, rc(B, s), rc(B, xo), rc(B, xi), rc(B, t)));
  out = ( (sol !== null) ? [ flat(sol[0]), flat(sol[1]) ] : null );
  ctx.zmemo.set(key, out);
  return out;
}

// The two-segment piece: by recursion if possible, otherwise (as use
// allows) with the ZZN solver.
//
function solve_two_piece(ctx, B, s, xo, xi, t, use, strict) {
  var r = rec_two_piece(ctx, B, s, xo, xi, t, strict);

  if ( (r !== null) || (use === ZZN_NONE) || ctx.budget_hit ) { return r; }
  return zzn_two_piece(ctx, B, s, xo, xi, t, use);
}

//----------------------------------------------------------------------------
// Non-recursive solvers
//----------------------------------------------------------------------------

// A single row or column, walked from s to t (appended).
//
function line_path(ctx, s, t) {
  var dx = Math.sign(t.x - s.x),
      dy = Math.sign(t.y - s.y),
      x  = s.x,
      y  = s.y;

  out_push(ctx, x, y);
  while ( (x !== t.x) || (y !== t.y) ) {
    x += dx;
    y += dy;
    out_push(ctx, x, y);
  }
}

// Exact orthogonal path s-t covering B, from the IPS construction in the ZZN
// library. Any size. Returns true, or false having appended nothing.
//
function exact_path(ctx, B, s, t) {
  var p = zzn.hamiltonianPath(B.h, B.w, rc(B, s), rc(B, t));

  ctx.exact_calls++;
  if (p === null) { return false; }
  out_push_rc(ctx, B, p);
  return true;
}

// Exact path with one diagonal step p-q, neither p nor q an endpoint: two
// orthogonal paths s-p and q-t that together cover B, a two-color ZZN
// instance (Lemma "two-path reduction"). Pairs that pass the color count are
// tried nearest t first.
//
function exact_diag_path(ctx, B, s, t) {
  var box_ex = ( (((B.w * B.h) % 2) === 1) ? 1 : 0 ),
      pairs  = [];

  for (var y = B.y0; y < (B.y0 + B.h); y++) {
    for (var x = B.x0; x < (B.x0 + B.w); x++) {
      for (var dy = -1; dy <= 1; dy += 2) {
        for (var dx = -1; dx <= 1; dx += 2) {
          var p = mkpt(x, y),
              q = mkpt(x + dx, y + dy);

          if (!in_box(B, q)) { continue; }
          if ( same_pt(p, s) || same_pt(p, t) || same_pt(q, s) || same_pt(q, t) ) { continue; }
          if ((path_excess(B, s, p) + path_excess(B, q, t)) !== box_ex)           { continue; }

          pairs.push({ p: p, q: q,
                       d: ( Math.abs(q.x - t.x) + Math.abs(q.y - t.y) +
                            Math.abs(p.x - t.x) + Math.abs(p.y - t.y) ) });
        }
      }
    }
  }
  pairs.sort(function (m, n) { return (m.d - n.d); });

  ctx.exact_calls++;
  for (var i = 0; i < pairs.length; i++) {
    var sol = zzn.optimized.solve(zzn.Instance(B.h, B.w, rc(B, s), rc(B, pairs[i].p),
                                                         rc(B, pairs[i].q), rc(B, t)));
    if (sol === null) { continue; }

    out_push_rc(ctx, B, sol[0]);
    out_push_rc(ctx, B, sol[1]);
    return true;
  }
  return false;
}

// A 3 x L strip (L odd) with one endpoint in the middle of a short end and
// the other next to it. Its only solutions have the diagonal step at an
// endpoint, which exact_diag_path excludes. Built directly (Lemma "strip3"),
// in a frame with u across the strip and v along it, from (1,0) to (1,1):
//
//   (1,0) (2,0), along the far column to (2,L-1), snake back through
//   columns 0 and 1 to row 2, then (0,1) (0,0) and the diagonal step to
//   (1,1).
//
function strip3_path(ctx, B, s, t) {
  var fr = box_frames(B);

  for (var i = 0; i < fr.length; i++) {
    var F = fr[i];
    if ( (F.w !== 3) || ((F.h % 2) === 0) ) { continue; }

    var ls  = frame_uv(F, s),
        lt  = frame_uv(F, t),
        fwd = ( (ls.u === 1) && (ls.v === 0) && (lt.u === 1) && (lt.v === 1) ),
        rev = ( (lt.u === 1) && (lt.v === 0) && (ls.u === 1) && (ls.v === 1) );
    if ( (!fwd) && (!rev) ) { continue; }

    var L   = F.h,
        loc = [[1, 0], [2, 0]],
        v;

    for (v = 1; v < L; v++) { loc.push([2, v]); }
    for (v = L - 1; v >= 2; v--) {
      if (((L - 1 - v) % 2) === 0) { loc.push([1, v]); loc.push([0, v]); }
      else                         { loc.push([0, v]); loc.push([1, v]); }
    }
    loc.push([0, 1]);
    loc.push([0, 0]);
    loc.push([1, 1]);

    if (!fwd) { loc.reverse(); }
    loc.forEach(function (q) {
      var c = frame_pt(F, q[0], q[1]);
      out_push(ctx, c.x, c.y);
    });
    return true;
  }
  return false;
}

// The non-recursive solvers for box B, steps 5 and 6. With limit set (inside
// the recursion), the exact solver with a diagonal step only runs on small
// or narrow boxes, since it may try many pairs.
//
function nonrec_path(ctx, B, s, t, need_diag, limit) {
  if (!need_diag) { return exact_path(ctx, B, s, t); }

  if ( (B.w === 3) || (B.h === 3) ) {
    if (strip3_path(ctx, B, s, t)) { return true; }
  }
  if ( limit &&
       ((B.w * B.h) > DIAG_MAX_AREA) &&
       (Math.min(B.w, B.h) > DIAG_NARROW) ) {
    return false;
  }
  return exact_diag_path(ctx, B, s, t);
}

//----------------------------------------------------------------------------
// Recursion
//----------------------------------------------------------------------------

// Append a path from s to t covering box B. Returns true, or false having
// appended nothing. Failures are cached (unless the budget cut them short).
//
function gen(ctx, B, s, t) {
  var key   = B.x0 + "," + B.y0 + "," + B.w + "," + B.h + "|" + s.x + "," + s.y + "|" + t.x + "," + t.y,
      start = ctx.ox.length;

  if (ctx.fail.has(key)) { return false; }

  if (gen_uncached(ctx, B, s, t)) { return true; }
  out_reset(ctx, start);
  if (!ctx.budget_hit) { ctx.fail.set(key, true); }
  return false;
}

function gen_uncached(ctx, B, s, t) {
  var need_diag = !compatible(B, s, t);

  ctx.calls++;
  if (ctx.calls > ctx.call_limit) { ctx.budget_hit = true; return false; }

  if ((B.w * B.h) === 1) {
    if (!same_pt(s, t)) { return false; }
    out_push(ctx, s.x, s.y);
    return true;
  }
  if (same_pt(s, t))                            { return false; }
  if ( (!need_diag) && (!ips_ok(B, s, t)) )     { return false; }
  if ( need_diag && (!diag_count_ok(B, s, t)) ) { return false; }

  if ( (B.w === 1) || (B.h === 1) ) {
    if (need_diag) { return false; }
    line_path(ctx, s, t);
    return true;
  }

  var frames = frames_by_score(B, s, t),
      F      = frames[0],
      Fe     = frame_pt(F, F.w - 1, 0),
      base   = gilbert_template(F),
      strict = true,
      saved  = ctx.strict_left,
      outer  = ctx.local_limit,
      found  = false,
      first, cut, round, m;

  base.canonical = ( (F.px === s.x) && (F.py === s.y) && same_pt(Fe, t) );

  var attempt = function (Fr, T, mode) {
    return try_template(ctx, Fr, T, s, t, need_diag, mode, strict);
  };

  // Steps 1 and 3 for one frame: its Gilbert template, the other kind, then
  // moved cuts of both. Each list is built only when needed, since the
  // Gilbert template usually works outright.
  //
  var line_with_moves = function (Fr) {
    if (ctx.calls > ctx.local_limit) { return false; }

    var T = ( (Fr === F) ? base : gilbert_template(Fr) ),
        U = flipped_template(Fr, T);

    var tries = [
      function () { return [T]; },
      function () { return ( (U === null) ? [] : [U] ); },
      function () { return moved_templates(Fr, T, s, t); },
      function () { return ( (U === null) ? [] : moved_templates(Fr, U, s, t) ); }
    ];

    for (var k = 0; k < tries.length; k++) {
      var list = tries[k]();
      for (var i = 0; (i < list.length) && (ctx.calls <= ctx.local_limit); i++) {
        if (attempt(Fr, list[i], "line")) { return true; }
        if (ctx.budget_hit)               { return false; }
      }
      if (ctx.calls > ctx.local_limit) { return false; }
    }
    return false;
  };

  // Steps 1-3.
  //
  var round_search = function () {
    if (line_with_moves(F))           { return true; }
    if (ctx.budget_hit)               { return false; }
    if (attempt(F, base, "loop_rec")) { return true; }
    if (ctx.budget_hit)               { return false; }
    for (var f = 1; f < frames.length; f++) {
      if (line_with_moves(frames[f])) { return true; }
      if (ctx.budget_hit)             { return false; }
    }
    return false;
  };

  // Two rounds, strict then relaxed. Boxes 3 or less across skip the strict
  // round, since long runs are forced there, and so does everything once
  // the strict budget is spent.
  //
  first = ( ((Math.min(B.w, B.h) <= 3) || (ctx.calls > ctx.strict_limit)) ? 1 : 0 );
  ctx.local_limit = Math.min(outer, ctx.calls + LOCAL_BUDGET + (LOCAL_PER_CELL * B.w * B.h));

  for (round = first;
       (round < 2) && (!found) && (!ctx.budget_hit) && (ctx.calls <= ctx.local_limit);
       round++) {
    strict          = (round === 0);
    ctx.strict_left = STRICT_TRIES;
    found           = round_search();
  }

  cut             = (ctx.calls > ctx.local_limit);
  ctx.strict_left = saved;
  ctx.local_limit = outer;
  if (found)          { return true; }
  if (ctx.budget_hit) { return false; }

  // Step 4, loops with the ZZN solver, catalogue-filtered then exact. If
  // the local budget cut steps 1-3 short, the Gilbert template and its
  // moved cuts are tried around it, as the plain search that needs no
  // extended options.
  //
  strict = false;
  if ( cut && attempt(F, base, "line") ) { return true; }
  if (ctx.budget_hit)                    { return false; }
  if (attempt(F, base, "loop_cat"))      { return true; }
  if (ctx.budget_hit)                    { return false; }
  if (attempt(F, base, "loop_zzn"))      { return true; }
  if (ctx.budget_hit)                    { return false; }
  if (cut) {
    var mv = moved_templates(F, base, s, t);
    for (m = 0; m < mv.length; m++) {
      if (attempt(F, mv[m], "line")) { return true; }
      if (ctx.budget_hit)            { return false; }
    }
  }

  // Steps 5 and 6.
  //
  return nonrec_path(ctx, B, s, t, need_diag, true);
}

//----------------------------------------------------------------------------
// Top level
//----------------------------------------------------------------------------

// Check a path given as coordinate arrays: correct endpoints, every cell
// exactly once, unit steps except for exactly the required number of
// diagonal steps. Returns null, or what is wrong.
//
function verify(w, h, s, t, xs, ys, need_diag) {
  var seen  = new Uint8Array(w * h),
      n     = xs.length,
      ndiag = 0;

  if (n !== (w * h))                                { return "path has " + n + " cells, expected " + (w * h); }
  if ( (xs[0] !== s.x) || (ys[0] !== s.y) )         { return "path starts at the wrong cell"; }
  if ( (xs[n - 1] !== t.x) || (ys[n - 1] !== t.y) ) { return "path ends at the wrong cell"; }

  for (var i = 0; i < n; i++) {
    var x = xs[i],
        y = ys[i];

    if ( (x < 0) || (x >= w) || (y < 0) || (y >= h) ) { return "cell outside the grid"; }
    if (seen[(y * w) + x])                             { return "cell (" + x + "," + y + ") used twice"; }
    seen[(y * w) + x] = 1;

    if (i > 0) {
      var ax = Math.abs(x - xs[i - 1]),
          ay = Math.abs(y - ys[i - 1]);

      if      ((ax + ay) === 1)            { continue; }
      else if ( (ax === 1) && (ay === 1) ) { ndiag++; }
      else                                 { return "non-adjacent step at index " + i; }
    }
  }
  if (ndiag !== ( need_diag ? 1 : 0 )) { return ndiag + " diagonal steps"; }
  return null;
}

// The st-Gilbert curve on a w x h rectangle from (sx,sy) to (tx,ty). See
// the header for the result.
//
function stgilbert(w, h, sx, sy, tx, ty) {
  var B = { x0: 0, y0: 0, w: w, h: h },
      s = mkpt(sx, sy),
      t = mkpt(tx, ty);

  if ( (w < 1) || (h < 1) )                 { return { status: "error", reason: "empty rectangle" }; }
  if ( (!in_box(B, s)) || (!in_box(B, t)) ) { return { status: "error", reason: "endpoint outside the rectangle" }; }

  var need_diag = !compatible(B, s, t);

  // Proven infeasible: s = t, IPS rejection, a diagonal step in a single row
  // or column, or the color count.
  //
  if ( same_pt(s, t) && ((w * h) > 1) )         { return { status: "infeasible", reason: "start and end are the same cell" }; }
  if ( (!need_diag) && (!ips_ok(B, s, t)) )     { return { status: "infeasible", reason: "no orthogonal path (IPS)" }; }
  if ( need_diag && ((w === 1) || (h === 1)) )  { return { status: "infeasible", reason: "no path in a single row or column" }; }
  if ( need_diag && (!diag_count_ok(B, s, t)) ) { return { status: "infeasible", reason: "both endpoints off the corner color of an odd rectangle" }; }

  var ctx = { calls: 0, zzn_calls: 0, exact_calls: 0, budget_hit: false,
              call_limit:   (CALL_BUDGET + (CALLS_PER_CELL * w * h)),
              local_limit:  (CALL_BUDGET + (CALLS_PER_CELL * w * h)),
              strict_limit: (STRICT_BUDGET + (STRICT_PER_CELL * w * h)),
              strict_left:  0,
              fail: new Map(), zmemo: new Map(), rmemo: new Map(),
              ox: [], oy: [] },
      fallback = false;

  var stats = function () {
    return { calls: ctx.calls, zzn_calls: ctx.zzn_calls, exact_calls: ctx.exact_calls,
             budget_hit: ctx.budget_hit, fallback: fallback };
  };

  // If the search fails, the non-recursive solvers on the whole rectangle,
  // without the size limit.
  //
  if (!gen(ctx, B, s, t)) {
    out_reset(ctx, 0);
    fallback = true;
    if (!nonrec_path(ctx, B, s, t, need_diag, false)) {
      return { status: "error", reason: "no path found (not a proof of infeasibility)", stats: stats() };
    }
  }

  var xs  = Int32Array.from(ctx.ox),
      ys  = Int32Array.from(ctx.oy),
      bad = verify(w, h, s, t, xs, ys, need_diag);
  if (bad !== null) { throw new Error("internal error, invalid path: " + bad); }

  ctx.ox = ctx.oy = null;

  // path ([[x,y], ...]) is built on first access. x and y hold the same path
  // as flat arrays, which is much lighter for large rectangles.
  //
  var res   = { status: "ok", x: xs, y: ys, stats: stats() },
      pairs = null;

  Object.defineProperty(res, "path", {
    enumerable: true,
    get: function () {
      if (pairs === null) {
        pairs = new Array(xs.length);
        for (var i = 0; i < xs.length; i++) { pairs[i] = [xs[i], ys[i]]; }
      }
      return pairs;
    }
  });
  return res;
}

module.exports = {
  stgilbert:  stgilbert,
  verify:     function (w, h, sx, sy, tx, ty, xs, ys) {
    var B = { x0: 0, y0: 0, w: w, h: h };
    return verify(w, h, mkpt(sx, sy), mkpt(tx, ty), xs, ys, !compatible(B, mkpt(sx, sy), mkpt(tx, ty)));
  },
  compatible: function (w, h, sx, sy, tx, ty) {
    return compatible({ x0: 0, y0: 0, w: w, h: h }, mkpt(sx, sy), mkpt(tx, ty));
  }
};

//----------------------------------------------------------------------------
// Command line
//----------------------------------------------------------------------------

if (require.main === module) {
  var argv = process.argv.slice(2).map(Number);

  if ( (argv.length !== 6) || argv.some(isNaN) ) {
    console.log("usage: node stgilbert.js w h sx sy tx ty");
    process.exit(1);
  }

  var res = stgilbert(argv[0], argv[1], argv[2], argv[3], argv[4], argv[5]);
  if (res.status !== "ok") {
    console.error(res.status + ": " + res.reason);
    process.exit(2);
  }

  // Written in chunks, since one string for millions of lines is too large.
  //
  var chunk = [];
  for (var i = 0; i < res.x.length; i++) {
    chunk.push(res.x[i] + " " + res.y[i]);
    if (chunk.length === 65536) {
      process.stdout.write(chunk.join("\n") + "\n");
      chunk = [];
    }
  }
  if (chunk.length > 0) { process.stdout.write(chunk.join("\n") + "\n"); }
}
