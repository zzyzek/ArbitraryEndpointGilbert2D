# SPDX-License-Identifier: CC0-1.0
#
# stgilbert.py
#
# Reference implementation of the st-Gilbert curve, Python port of
# js/stgilbert.js. The paths are identical to the JavaScript and C versions.
# The header of js/stgilbert.js describes the method and defines the terms
# (box, frame, template, schedule, junction, plan, loop). In brief:
#
#   The rectangle is cut with the Gilbert curve's templates, in the frame
#   whose canonical endpoints are nearest s and t. The pieces are visited
#   with s's piece first and t's last, joined at junctions on the cuts. If
#   s and t share a piece, the path loops out of it and back, and that piece
#   holds two segments.
#
#   Search order at each box:
#
#     1. the best frame, each piece visited once: its Gilbert template, the
#        other template kind, then moved cuts of both,
#     2. loops in the best frame's Gilbert template, the two-segment piece
#        split by a straight cut and solved recursively,
#     3. the other seven frames, as in 1,
#
#   twice: first strictly (no straight run longer than MAX_RUN), then without
#   that limit. Then the non-recursive solvers:
#
#     4. loops whose two-segment piece goes to the two-color Zig-Zag
#        Numberlink (ZZN) solver: first skipping thin pieces that a ZZN
#        catalogue entry rejects, then exactly,
#     5. the 3 x (odd) strip construction,
#     6. exact solvers from the ZZN library: the IPS construction for an
#        orthogonal path, or the ZZN solver on the two paths s-p and q-t
#        around a diagonal step p-q.
#
#   If the search of the whole rectangle fails, the exact solvers run on the
#   whole rectangle without the size limit used inside the recursion
#   (stats["fallback"] = True).
#
# Coordinates are (x, y) with 0 <= x < w, 0 <= y < h. "Counterclockwise" is
# taken with x pointing right and y pointing up. Set CCW_SIGN to -1 for
# screen coordinates (y pointing down).
#
# Usage:
#
#   python3 stgilbert.py w h sx sy tx ty     prints the path, one "x y" per line
#   python3 stgilbert.py < instances.txt     batch mode, same output as tests/batch.js
#
# or, as a module:
#
#   from stgilbert import stgilbert
#   res = stgilbert(w, h, sx, sy, tx, ty)
#   # res["status"]: "ok" | "infeasible" | "error"
#   # res["path"]:   [(x, y), ...] from (sx,sy) to (tx,ty)     (when "ok")
#   # res["reason"]: explanation                                (otherwise)
#   # res["stats"]:  work counters and which solvers were used
#
# The zzn package (the two-color Zig-Zag Numberlink library, lib/python of
# r2k2zzn) must be alongside.
#

import sys
from collections import namedtuple

import zzn
from zzn import optimized as zzn_optimized

# CCW_SIGN         orientation convention for "counterclockwise" (see above)
# MAX_RUN          longest straight run allowed in the strict round; the
#                  Gilbert curve's own maximum
# MOVED_CUTS       how many moved cuts of each template kind to try
# STRICT_TRIES     solved plans the strict round may reject in one box
#                  before giving up on that box
# STRICT_BUDGET    calls after which the strict round is skipped, plus ...
# STRICT_PER_CELL  ... this many per cell of the rectangle
# LOCAL_BUDGET     calls one box's recursive search (steps 1-3) may use,
#                  plus ...
# LOCAL_PER_CELL   ... this many per cell of the box (within its parent's)
# CALL_BUDGET      cap on all calls, plus ...
# CALLS_PER_CELL   ... this many per cell of the rectangle
# ZZN_BUDGET       cap on ZZN solver calls for two-segment pieces
# DIAG_MAX_AREA    inside the recursion, the exact solver with a diagonal
#                  step runs only on boxes of at most this area ...
# DIAG_NARROW      ... or with a short side of at most this
# THIN             the ZZN library's thin threshold: a box with a side of at
#                  most this is decided by the plug DP
#
CCW_SIGN        = 1
MAX_RUN         = 6
MOVED_CUTS      = 16
STRICT_TRIES    = 32
STRICT_BUDGET   = 20000
STRICT_PER_CELL = 50
LOCAL_BUDGET    = 2000
LOCAL_PER_CELL  = 100
CALL_BUDGET     = 4000000
CALLS_PER_CELL  = 4
ZZN_BUDGET      = 1000
DIAG_MAX_AREA   = 144
DIAG_NARROW     = 8
THIN            = 10

# How each search mode may use the ZZN solver on a two-segment piece: not at
# all, skipping thin pieces the catalogue rejects, or exactly.
#
ZZN_NONE, ZZN_CAT, ZZN_EXACT = 0, 1, 2
ZZN_USE = { "line": ZZN_NONE, "loop_rec": ZZN_NONE, "loop_cat": ZZN_CAT, "loop_zzn": ZZN_EXACT }

#----------------------------------------------------------------------------
# Cells, boxes and frames
#----------------------------------------------------------------------------
#
# Cells are (x, y) tuples.
#

Box      = namedtuple("Box", "x0 y0 w h")
Frame    = namedtuple("Frame", "px py ax ay bx by w h")
Junction = namedtuple("Junction", "x y diag tie rank")


def in_box(B, q):
  return ( (B.x0 <= q[0] < (B.x0 + B.w)) and
           (B.y0 <= q[1] < (B.y0 + B.h)) )


def box_center(B):
  return ( B.x0 + ((B.w - 1) / 2), B.y0 + ((B.h - 1) / 2) )


def frame_pt(F, u, v):
  return ( F.px + (u * F.ax) + (v * F.bx), F.py + (u * F.ay) + (v * F.by) )


# Local coordinates (u, v) of q.
#
def frame_uv(F, q):
  dx = q[0] - F.px
  dy = q[1] - F.py
  return ( (dx * F.ax) + (dy * F.ay), (dx * F.bx) + (dy * F.by) )


# The box covered by the local rectangle [u0, u0+w) x [v0, v0+h) of frame F.
#
def local_box(F, u0, v0, w, h):
  p = frame_pt(F, u0, v0)
  q = frame_pt(F, u0 + w - 1, v0 + h - 1)
  return Box(min(p[0], q[0]), min(p[1], q[1]), abs(p[0] - q[0]) + 1, abs(p[1] - q[1]) + 1)


# The eight frames of a box: each corner, with the major direction along
# either of its two edges. Frames with the major direction along the longer
# side come first, as in the Gilbert curve's top-level call.
#
def box_frames(B):
  x1  = B.x0 + B.w - 1
  y1  = B.y0 + B.h - 1
  lng = []
  sht = []

  for (cx, cy) in [ (B.x0, B.y0), (x1, B.y0), (B.x0, y1), (x1, y1) ]:
    ix = ( 1 if (cx == B.x0) else -1 )
    iy = ( 1 if (cy == B.y0) else -1 )
    fx = Frame(cx, cy, ix, 0, 0, iy, B.w, B.h)
    fy = Frame(cx, cy, 0, iy, ix, 0, B.h, B.w)

    if B.w >= B.h: lng.append(fx); sht.append(fy)
    else:          lng.append(fy); sht.append(fx)
  return lng + sht


# The frames of B ordered by the Manhattan distance from s to the frame's
# origin plus the distance from t to its canonical end, ties in box_frames
# order. When s and t are the corners of one edge, the first is the frame
# the Gilbert curve uses from s to t.
#
def frames_by_score(B, s, t):
  def dist(F):
    e = frame_pt(F, F.w - 1, 0)
    return ( abs(s[0] - F.px) + abs(s[1] - F.py) +
             abs(t[0] - e[0]) + abs(t[1] - e[1]) )

  return sorted(box_frames(B), key = dist)

#----------------------------------------------------------------------------
# Colors and feasibility
#----------------------------------------------------------------------------

# Checkerboard color compatibility of s and t in box B: the condition for an
# orthogonal path from s to t covering B to be possible at all.
#
def compatible(B, s, t):
  cs = (s[0] + s[1]) & 1
  ct = (t[0] + t[1]) & 1
  cc = (B.x0 + B.y0) & 1

  if ((B.w * B.h) % 2) == 0: return (cs != ct)
  return ( (cs == cc) and (ct == cc) )


# Excess (corner-colored cells minus the others) of an orthogonal path from
# a to b in box B: +1 if both ends have the corner color, -1 if neither
# does, and 0 otherwise.
#
def path_excess(B, a, b):
  cc = (B.x0 + B.y0) & 1
  ca = (a[0] + a[1]) & 1
  cb = (b[0] + b[1]) & 1

  if ca != cb: return 0
  return ( 1 if (ca == cc) else -1 )


# Can B have a path s-t with exactly one diagonal step, by the color count?
# Cutting the path at its diagonal step leaves two orthogonal paths whose
# excesses add up to B's (1 if B is odd, else 0). In an odd box that is
# impossible when both s and t are off the corner color.
#
def diag_count_ok(B, s, t):
  cc = (B.x0 + B.y0) & 1

  if ((B.w * B.h) % 2) == 0: return True
  return ( (((s[0] + s[1]) & 1) == cc) or (((t[0] + t[1]) & 1) == cc) )


# Cell q of box B as a ZZN library cell, (row, col) local to B.
#
def rc(B, q):
  return ( q[1] - B.y0, q[0] - B.x0 )


# IPS acceptability: does B have an orthogonal Hamiltonian path s-t?
#
def ips_ok(B, s, t):
  return zzn.acceptable(B.h, B.w, rc(B, s), rc(B, t))

#----------------------------------------------------------------------------
# Templates
#----------------------------------------------------------------------------

# gilbert: the template is the Gilbert curve's own for its frame.
# canonical: and the endpoints are the frame's canonical endpoints.
#
class Template:
  __slots__ = ("kind", "w2", "h2", "boxes", "gilbert", "canonical")

  def __init__(self, kind, w2, h2, boxes):
    self.kind      = kind
    self.w2        = w2
    self.h2        = h2
    self.boxes     = boxes
    self.gilbert   = False
    self.canonical = False


# Half of a side of length len in direction dir, rounded the way the Gilbert
# curve's floor division of a signed vector rounds it (up for a negative
# direction).
#
def half(n, d):
  return ( ((n + 1) // 2) if (d < 0) else (n // 2) )


# A template of the given kind in frame F, cut at w2 (and h2 for kind 3).
#
def template_at(F, kind, w2, h2):
  w = F.w
  h = F.h

  if kind == 2:
    return Template(2, w2, 0, [ local_box(F, 0, 0, w2, h), local_box(F, w2, 0, w - w2, h) ])
  return Template(3, w2, h2, [ local_box(F, 0, 0, w2, h2),
                               local_box(F, 0, h2, w, h - h2),
                               local_box(F, w2, 0, w - w2, h2) ])


# The Gilbert template for frame F, with the Gilbert curve's cut arithmetic:
# halves rounded as in half(), and an odd half increased by one so the
# pieces stay parity friendly.
#
def gilbert_template(F):
  w  = F.w
  h  = F.h
  w2 = half(w, F.ax + F.ay)
  h2 = half(h, F.bx + F.by)

  if (2 * w) > (3 * h):
    if ((w2 % 2) == 1) and (w > 2): w2 += 1
    T = template_at(F, 2, w2, 0)
  else:
    if ((h2 % 2) == 1) and (h > 2): h2 += 1
    T = template_at(F, 3, w2, h2)
  T.gilbert = True
  return T


# The template of the other kind for frame F, cut at the midpoints, or None
# if a piece would be empty.
#
def flipped_template(F, base):
  w2 = half(F.w, F.ax + F.ay)
  h2 = half(F.h, F.bx + F.by)

  if base.kind == 3:
    if (w2 < 1) or (w2 >= F.w): return None
    return template_at(F, 2, w2, 0)
  if (h2 < 1) or (h2 >= F.h) or (w2 < 1) or (w2 >= F.w): return None
  return template_at(F, 3, w2, h2)


# Moved cuts: templates of the same kind as base with the cut(s) shifted,
# only where s and t land in different pieces, nearest the original cut
# first, at most MOVED_CUTS of them (the original cut excluded).
#
def moved_templates(F, base, s, t):
  ls   = frame_uv(F, s)
  lt   = frame_uv(F, t)
  cand = []

  def part(l, w2, h2):
    return ( 1 if (l[1] >= h2) else ( 0 if (l[0] < w2) else 2 ) )

  if base.kind == 2:
    for w2 in range(1, F.w):
      if (ls[0] < w2) == (lt[0] < w2): continue
      if w2 == base.w2:                continue
      cand.append( (abs(w2 - base.w2), 0, w2) )
  else:

    # Rings of increasing distance from the original cut, stopping once a
    # ring completes MOVED_CUTS candidates. This gives the same result as
    # sorting every cut, at a cost that doesn't grow with the box.
    #
    d = 1
    while (d <= (F.w + F.h)) and (len(cand) < MOVED_CUTS):
      for dh in range(-d, d + 1):
        rest = d - abs(dh)
        dws  = ( [0] if (rest == 0) else [-rest, rest] )
        h2   = base.h2 + dh
        if (h2 < 1) or (h2 >= F.h): continue

        for dw in dws:
          w2 = base.w2 + dw
          if (w2 < 1) or (w2 >= F.w):                continue
          if part(ls, w2, h2) == part(lt, w2, h2):   continue
          cand.append( (d, h2, w2) )
      d += 1

  cand.sort()
  return [ template_at(F, base.kind, c[2], c[1]) for c in cand[:MOVED_CUTS] ]

#----------------------------------------------------------------------------
# Junctions and schedules
#----------------------------------------------------------------------------

# Rank of junction (x, y) between pieces ia and ib, 0 best: the distance
# along the cut from where the Gilbert curve puts its junction. For kind 2
# that is either end of the cut (ties to v = 0, the canonical edge). For
# kind 3 it is the end of each cut away from the point where the three
# pieces meet. Returns (rank, tie).
#
def junction_rank(F, tmpl, ia, ib, x, y):
  lx = frame_uv(F, x)
  ly = frame_uv(F, y)
  lo = min(ia, ib)
  hi = max(ia, ib)

  if tmpl.kind == 2:
    rx = min(lx[1], F.h - 1 - lx[1])
    ry = min(ly[1], F.h - 1 - ly[1])
    return ( min(rx, ry), min(lx[1], ly[1]) )
  if (lo == 0) and (hi == 1): return ( min(lx[0], ly[0]), 0 )
  if (lo == 1) and (hi == 2): return ( min(F.w - 1 - lx[0], F.w - 1 - ly[0]), 0 )
  return ( min(lx[1], ly[1]), 0 )


# All junctions from piece ia to piece ib, bucketed by rank: a cell x of
# piece ia and a cell y of piece ib, orthogonally adjacent, or diagonally
# adjacent when the path's diagonal step may go there. Only the boundary
# cells of piece ia are scanned.
#
def junctions(F, tmpl, ia, ib, allow_diag):
  X       = tmpl.boxes[ia]
  Y       = tmpl.boxes[ib]
  x1      = X.x0 + X.w - 1
  y1      = X.y0 + X.h - 1
  buckets = []

  for yy in range(X.y0, y1 + 1):
    edge_row = ( (yy == X.y0) or (yy == y1) )
    step     = ( 1 if edge_row else max(1, X.w - 1) )

    for xx in range(X.x0, x1 + 1, step):
      for dy in (-1, 0, 1):
        for dx in (-1, 0, 1):
          dg = ( (dx != 0) and (dy != 0) )

          if (dx == 0) and (dy == 0): continue
          if dg and (not allow_diag): continue

          p = (xx, yy)
          q = (xx + dx, yy + dy)
          if not in_box(Y, q): continue

          rk, tie = junction_rank(F, tmpl, ia, ib, p, q)
          while len(buckets) <= rk: buckets.append([])
          buckets[rk].append(Junction(p, q, dg, tie, rk))

  for b in buckets: b.sort(key = lambda c: c.tie)
  return buckets


# Schedules: lists of piece indices, s's piece (is_) first and t's piece
# (it) last. If is_ = it, the schedule is a loop starting and ending there;
# kind 3 then has two loops, one in each direction.
#
def schedules(tmpl, is_, it):
  if tmpl.kind == 2: return [ ( [is_, it] if (is_ != it) else [is_, 1 - is_, is_] ) ]
  if is_ != it:      return [ [is_, 3 - is_ - it, it] ]

  o = [ i for i in (0, 1, 2) if (i != is_) ]
  return [ [is_, o[0], o[1], is_], [is_, o[1], o[0], is_] ]


# Is a loop counterclockwise? Taken from the signed area of a polygon: for
# kind 3, the centers of the three pieces in schedule order; for kind 2, the
# exit junction (c0), the other piece, the re-entry junction (cL) and the
# two-segment piece.
#
def loop_is_ccw(tmpl, sched, c0, cL):
  def mid(c):
    return ( (c.x[0] + c.y[0]) / 2, (c.x[1] + c.y[1]) / 2 )

  if tmpl.kind == 3:
    poly = [ box_center(tmpl.boxes[sched[j]]) for j in range(3) ]
  else:
    poly = [ mid(c0), box_center(tmpl.boxes[sched[1]]), mid(cL), box_center(tmpl.boxes[sched[0]]) ]

  area = 0
  for i in range(len(poly)):
    a = poly[i]
    b = poly[(i + 1) % len(poly)]
    area += (a[0] * b[1]) - (b[0] * a[1])
  return ((CCW_SIGN * area) > 0)

#----------------------------------------------------------------------------
# Search context and output buffer
#----------------------------------------------------------------------------
#
# The path under construction is kept in ctx.ox, ctx.oy, appended to as
# pieces are solved and truncated back when an attempt fails.
#

class Ctx:
  def __init__(self, w, h):
    self.calls        = 0
    self.zzn_calls    = 0
    self.exact_calls  = 0
    self.budget_hit   = False
    self.call_limit   = CALL_BUDGET + (CALLS_PER_CELL * w * h)
    self.local_limit  = CALL_BUDGET + (CALLS_PER_CELL * w * h)
    self.strict_limit = STRICT_BUDGET + (STRICT_PER_CELL * w * h)
    self.strict_left  = 0
    self.fail         = set()
    self.zmemo        = {}
    self.rmemo        = {}
    self.ox           = []
    self.oy           = []

  def push(self, x, y):
    self.ox.append(x)
    self.oy.append(y)

  def reset(self, n):
    del self.ox[n:]
    del self.oy[n:]

  # Append a ZZN library path ((row, col) cells local to box B).
  #
  def push_rc(self, B, p):
    for (r, c) in p: self.push(c + B.x0, r + B.y0)


# Longest straight run, in cells, of the output from index start on.
#
def longest_run(ctx, start):
  X    = ctx.ox
  Y    = ctx.oy
  best = ( 1 if (len(X) > start) else 0 )
  run  = 1

  for i in range(start + 1, len(X)):
    ok = ( (i >= (start + 2)) and
           ((X[i] - X[i - 1]) == (X[i - 1] - X[i - 2])) and
           ((Y[i] - Y[i - 1]) == (Y[i - 1] - Y[i - 2])) )
    run  = ( (run + 1) if ok else 2 )
    best = max(best, run)
  return best

#----------------------------------------------------------------------------
# Plans
#----------------------------------------------------------------------------
#
# plan_shape checks a plan cheaply and works out where its diagonal step, if
# any, goes. plan_solve then solves its pieces.
#

class Plan:
  __slots__ = ("segs", "loop", "pref", "forced", "own", "ties", "zzn_use", "strict")


# The longest straight run a one-path piece is likely to force, from its
# shape alone. A 1-wide piece is a single line. In a 2- or 3-wide piece, the
# part beyond both endpoints along its length is covered out and back, which
# runs its whole length (proved for 2 wide, Lemma "forced hairpins";
# observed for 3 wide).
#
def forced_run(B, a, b):
  L = max(B.w, B.h)

  if min(B.w, B.h) == 1: return L
  if min(B.w, B.h) > 3:  return 0

  pa = ( (a[0] - B.x0) if (B.w >= B.h) else (a[1] - B.y0) )
  pb = ( (b[0] - B.x0) if (B.w >= B.h) else (b[1] - B.y0) )
  return ( max(min(pa, pb), L - 1 - max(pa, pb)) + 1 )


# The pieces of a plan with their (virtual) endpoints, or None if the plan
# is ruled out: a one-segment piece that is not IPS acceptable, or a number
# of diagonal steps other than the one required. A piece whose endpoints
# aren't color compatible takes the diagonal step itself. pref is how late
# in the schedule the diagonal step goes, forced the largest forced_run of a
# piece.
#
def plan_shape(tmpl, sched, jn, s, t, need_diag):
  k     = len(jn)
  loop  = (sched[0] == sched[k])
  segs  = []
  ndiag = 0
  pref  = 0
  frc   = 0

  for j in range(k):
    if jn[j].diag:
      ndiag += 1
      pref   = (2 * j) + 1

  for i in range(k + 1):
    B = tmpl.boxes[sched[i]]
    a = ( s if (i == 0) else jn[i - 1].y )
    b = ( t if (i == k) else jn[i].x )

    segs.append( (B, a, b) )
    if loop and ((i == 0) or (i == k)): continue

    if a == b:
      if (B.w * B.h) != 1: return None
      continue
    if compatible(B, a, b):
      if not ips_ok(B, a, b): return None
    else:
      ndiag += 1
      pref   = 2 * i
    frc = max(frc, forced_run(B, a, b))

  if ndiag != ( 1 if need_diag else 0 ): return None

  P        = Plan()
  P.segs   = segs
  P.loop   = loop
  P.pref   = pref
  P.forced = frc
  return P


# Shape a plan and, if it isn't ruled out, add it to plans. The Gilbert
# curve's own plan (Gilbert template, canonical endpoints, every junction at
# rank 0) is exempt from the strict round.
#
def shape_into(plans, tmpl, sc, jn, s, t, need_diag, zzn_use, strict):
  P = plan_shape(tmpl, sc, jn, s, t, need_diag)
  if P is None: return

  own = ( tmpl.gilbert and tmpl.canonical and all((c.rank == 0) for c in jn) )
  if strict and (not own) and (P.forced > MAX_RUN): return

  P.own     = own
  P.ties    = tuple(c.tie for c in jn)
  P.zzn_use = zzn_use
  P.strict  = strict
  plans.append(P)


# Solve a plan: the two-segment piece first (if any), then each one-segment
# piece by the recursion. Appends the whole path and returns True, or
# returns False having appended nothing.
#
def plan_solve(ctx, P):
  segs  = P.segs
  k     = len(segs) - 1
  start = len(ctx.ox)
  zp    = None

  ctx.calls += 1
  if ctx.calls > ctx.call_limit:
    ctx.budget_hit = True
    return False

  if P.loop:
    zp = solve_two_piece(ctx, segs[0][0], segs[0][1], segs[0][2], segs[k][1], segs[k][2],
                         P.zzn_use, P.strict)
    if zp is None: return False

  for i in range(k + 1):
    if P.loop and ((i == 0) or (i == k)):
      f = zp[ 0 if (i == 0) else 1 ]
      ctx.ox.extend(f[0])
      ctx.oy.extend(f[1])
      continue
    if not gen(ctx, segs[i][0], segs[i][1], segs[i][2]):
      ctx.reset(start)
      return False

  # Strict round: reject the plan if what it produced, its sub-pieces
  # included, has a straight run longer than MAX_RUN. A shape estimate isn't
  # enough, since a harmless-looking plan can hand a sub-piece endpoints that
  # force a long run.
  #
  if P.strict and (not P.own) and (longest_run(ctx, start) > MAX_RUN):
    ctx.reset(start)
    ctx.strict_left -= 1
    return False
  return True


# Try shaped plans in order: the diagonal step as late as possible, then
# junction tie order. Returns True if one solved.
#
def try_plans(ctx, plans):
  plans.sort(key = lambda P: (-P.pref, P.ties))

  for P in plans:
    if ( P.strict and
         ( (ctx.strict_left <= 0) or (ctx.calls > ctx.strict_limit) ) ):
      return False
    if ctx.calls > ctx.local_limit: return False
    if plan_solve(ctx, P):          return True
    if ctx.budget_hit:              return False
  return False


# Every tuple of one rank per junction (rank j at most maxr[j]) summing to
# total.
#
def rank_tuples(maxr, total):
  out = []
  cur = []

  def rec(j, left):
    if j == (len(maxr) - 1):
      if left <= maxr[j]: out.append(cur + [left])
      return
    for r in range(min(maxr[j], left) + 1):
      cur.append(r)
      rec(j + 1, left - r)
      cur.pop()

  rec(0, total)
  return out


# Plans of a schedule that visits each piece once, by increasing total
# junction rank. For canonical endpoints the first is the Gilbert curve's
# own plan.
#
def try_line(ctx, tmpl, sc, J, s, t, need_diag, strict):
  maxr = [ (len(b) - 1) for b in J ]
  top  = sum(maxr)

  for total in range(top + 1):
    plans = []

    for tu in rank_tuples(maxr, total):
      combos = [[]]
      for j, r in enumerate(tu):
        combos = [ (c + [cand]) for c in combos for cand in J[j][r] ]
      for jn in combos:
        shape_into(plans, tmpl, sc, jn, s, t, need_diag, ZZN_NONE, strict)

    if try_plans(ctx, plans): return True
    if ctx.budget_hit:        return False
  return False


# Plans of a loop schedule in one direction (want_ccw). The exit (c0) and
# re-entry (cL) junctions of the two-segment piece are chosen first, by
# total rank, then the middle junction (kind 3).
#
def try_loop(ctx, tmpl, sc, J, s, t, need_diag, want_ccw, zzn_use, strict):
  k  = len(J)
  X  = tmpl.boxes[sc[0]]
  J0 = J[0]
  JL = J[k - 1]
  JM = ( J[1] if (k == 3) else None )
  m0 = len(J0) - 1
  mL = len(JL) - 1

  # For kind 3 the schedule alone fixes the direction.
  #
  if (tmpl.kind == 3) and (loop_is_ccw(tmpl, sc, None, None) != want_ccw): return False

  for total in range(m0 + mL + 1):
    for r0 in range(max(0, total - mL), min(total, m0) + 1):
      for c0 in J0[r0]:
        for cL in JL[total - r0]:
          if (tmpl.kind == 2) and (loop_is_ccw(tmpl, sc, c0, cL) != want_ccw): continue
          if not two_quick(X, s, c0.x, cL.y, t):                             continue

          nmid = ( 1 if (JM is None) else len(JM) )
          for mr in range(nmid):
            plans = []
            mids  = ( [None] if (JM is None) else JM[mr] )

            for cm in mids:
              jn = ( [c0, cL] if (cm is None) else [c0, cm, cL] )
              shape_into(plans, tmpl, sc, jn, s, t, need_diag, zzn_use, strict)

            if try_plans(ctx, plans): return True
            if ctx.budget_hit:        return False
  return False


# Try the plans of template tmpl in one mode:
#
#   "line"      schedules that visit each piece once,
#   "loop_rec"  loops, the two-segment piece split by recursion only,
#   "loop_cat"  loops, the two-segment piece may use the ZZN solver, but
#               thin pieces rejected by the ZZN catalogue are skipped,
#   "loop_zzn"  loops, the two-segment piece may use the ZZN solver.
#
# Loops are tried counterclockwise first, then clockwise.
#
def try_template(ctx, F, tmpl, s, t, need_diag, mode, strict):
  is_  = -1
  it   = -1
  want = (mode != "line")

  for i, B in enumerate(tmpl.boxes):
    if in_box(B, s): is_ = i
    if in_box(B, t): it  = i

  scheds = schedules(tmpl, is_, it)
  jcache = []
  for sc in scheds:
    if (sc[0] == sc[-1]) != want: jcache.append([])
    else:                         jcache.append([ junctions(F, tmpl, sc[j], sc[j + 1], need_diag) for j in range(len(sc) - 1) ])

  for pss in range(2):
    for sc, J in zip(scheds, jcache):
      loop = (sc[0] == sc[-1])
      ok   = False

      if loop != want:                        continue
      if any((len(b) == 0) for b in J):       continue

      if   loop:       ok = try_loop(ctx, tmpl, sc, J, s, t, need_diag, (pss == 0), ZZN_USE[mode], strict)
      elif pss == 0:   ok = try_line(ctx, tmpl, sc, J, s, t, need_diag, strict)

      if ok:             return True
      if ctx.budget_hit: return False
  return False

#----------------------------------------------------------------------------
# Two-segment pieces
#----------------------------------------------------------------------------
#
# A loop leaves its two-segment piece B with two paths to find, s-xo (s to
# the exit) and xi-t (re-entry to t), that together cover B. A solution is
# returned as ((xs0, ys0), (xs1, ys1)), the two paths as coordinate lists.
#

# Position of a boundary cell going around box B, or -1 for an interior cell
# (or a box too thin to have an interior).
#
def perim_index(B, q):
  x = q[0] - B.x0
  y = q[1] - B.y0
  w = B.w
  h = B.h

  if (w < 2) or (h < 2): return -1
  if y == 0:             return x
  if x == (w - 1):       return (w - 1) + y
  if y == (h - 1):       return (w - 1) + (h - 1) + (w - 1 - x)
  if x == 0:             return (2 * (w - 1)) + (h - 1) + (h - 1 - y)
  return -1


# Necessary conditions for the two-segment piece: four distinct endpoints,
# the color count (the two excesses add up to B's), and planarity: if all
# four endpoints are on the boundary, {s, xo} and {xi, t} must not interleave
# around it.
#
def two_quick(B, s, xo, xi, t):
  e = [s, xo, xi, t]

  if len(set(e)) != 4: return False

  box_ex = ( 1 if (((B.w * B.h) % 2) == 1) else 0 )
  if (path_excess(B, s, xo) + path_excess(B, xi, t)) != box_ex: return False

  k = [ perim_index(B, c) for c in e ]
  if all((v >= 0) for v in k):
    lo = min(k[0], k[1])
    hi = max(k[0], k[1])
    i2 = ( lo < k[2] < hi )
    i3 = ( lo < k[3] < hi )
    if i2 != i3: return False
  return True


# Solve the two-segment piece by recursion: a straight cut with s and xo on
# one side and xi and t on the other, each side an ordinary one-path box.
# Cuts whose sides force no straight run longer than MAX_RUN come first
# (with strict set, they are the only ones tried). Within that, cuts nearest
# the middle, then the longer side's, then vertical. Memoized.
#
def rec_two_piece(ctx, B, s, xo, xi, t, strict):
  key  = (B, s, xo, xi, t, strict)
  cuts = []

  if key in ctx.rmemo:            return ctx.rmemo[key]
  if not two_quick(B, s, xo, xi, t):
    ctx.rmemo[key] = None
    return None

  def add(vert, c, n, other):
    def side(q):
      return ( (q[0] < (B.x0 + c)) if vert else (q[1] < (B.y0 + c)) )

    if (side(s) != side(xo)) or (side(xi) != side(t)) or (side(s) == side(xi)): return
    cuts.append( (abs((2 * c) - n) / n, ( 0 if (n >= other) else 1 ), ( 0 if vert else 1 ), c, vert) )

  for c in range(1, B.w): add(True, c, B.w, B.h)
  for c in range(1, B.h): add(False, c, B.h, B.w)
  cuts.sort()

  for pss in range( 1 if strict else 2 ):
    for cu in cuts:
      c     = cu[3]
      vert  = cu[4]
      P     = ( Box(B.x0, B.y0, c, B.h) if vert else Box(B.x0, B.y0, B.w, c) )
      Q     = ( Box(B.x0 + c, B.y0, B.w - c, B.h) if vert else Box(B.x0, B.y0 + c, B.w, B.h - c) )
      start = len(ctx.ox)

      if not in_box(P, s): P, Q = Q, P

      frc = max(forced_run(P, s, xo), forced_run(Q, xi, t))
      if (pss == 0) and (frc > MAX_RUN):  continue
      if (pss == 1) and (frc <= MAX_RUN): continue

      if (not compatible(P, s, xo)) or (not compatible(Q, xi, t)): continue
      if (not ips_ok(P, s, xo)) or (not ips_ok(Q, xi, t)):         continue

      if gen(ctx, P, s, xo):
        mid = len(ctx.ox)
        if gen(ctx, Q, xi, t):
          res = ( (ctx.ox[start:mid], ctx.oy[start:mid]), (ctx.ox[mid:], ctx.oy[mid:]) )
          ctx.reset(start)
          ctx.rmemo[key] = res
          return res
      ctx.reset(start)
      if ctx.budget_hit: return None

  ctx.rmemo[key] = None
  return None


# Solve the two-segment piece with the ZZN solver (memoized).
#
# On a thin piece (a side of at most THIN) the library decides exactly with
# a plug DP, which is slow to reject. With use = ZZN_CAT such a piece is
# skipped (not memoized) if a catalogue entry fires. The catalogue is proved
# sound only when both sides are at least 11, so this is a filter for a
# first pass, and the exact pass follows it.
#
def zzn_two_piece(ctx, B, s, xo, xi, t, use):
  key = (B, s, xo, xi, t)

  if key in ctx.zmemo: return ctx.zmemo[key]

  if ( (use == ZZN_CAT) and
       (min(B.w, B.h) <= THIN) and
       (zzn.fires(B.h, B.w, rc(B, s), rc(B, xo), rc(B, xi), rc(B, t)) is not None) ):
    return None

  ctx.zzn_calls += 1
  if ctx.zzn_calls > ZZN_BUDGET:
    ctx.budget_hit = True
    return None

  sol = zzn_optimized.solve(zzn.Instance(B.h, B.w, rc(B, s), rc(B, xo), rc(B, xi), rc(B, t)))
  res = None
  if sol is not None:
    res = tuple( ([ (c + B.x0) for (r, c) in p ], [ (r + B.y0) for (r, c) in p ]) for p in sol )
  ctx.zmemo[key] = res
  return res


# The two-segment piece: by recursion if possible, otherwise (as use allows)
# with the ZZN solver.
#
def solve_two_piece(ctx, B, s, xo, xi, t, use, strict):
  r = rec_two_piece(ctx, B, s, xo, xi, t, strict)

  if (r is not None) or (use == ZZN_NONE) or ctx.budget_hit: return r
  return zzn_two_piece(ctx, B, s, xo, xi, t, use)

#----------------------------------------------------------------------------
# Non-recursive solvers
#----------------------------------------------------------------------------

def sign(v):
  return ( 1 if (v > 0) else ( -1 if (v < 0) else 0 ) )


# A single row or column, walked from s to t (appended).
#
def line_path(ctx, s, t):
  dx = sign(t[0] - s[0])
  dy = sign(t[1] - s[1])
  x, y = s

  ctx.push(x, y)
  while (x, y) != t:
    x += dx
    y += dy
    ctx.push(x, y)


# Exact orthogonal path s-t covering B, from the IPS construction in the ZZN
# library. Any size. Returns True, or False having appended nothing.
#
def exact_path(ctx, B, s, t):
  p = zzn.hamiltonian_path(B.h, B.w, rc(B, s), rc(B, t))

  ctx.exact_calls += 1
  if p is None: return False
  ctx.push_rc(B, p)
  return True


# Exact path with one diagonal step p-q, neither p nor q an endpoint: two
# orthogonal paths s-p and q-t that together cover B, a two-color ZZN
# instance (Lemma "two-path reduction"). Pairs that pass the color count are
# tried nearest t first.
#
def exact_diag_path(ctx, B, s, t):
  box_ex = ( 1 if (((B.w * B.h) % 2) == 1) else 0 )
  pairs  = []

  for y in range(B.y0, B.y0 + B.h):
    for x in range(B.x0, B.x0 + B.w):
      for dy in (-1, 1):
        for dx in (-1, 1):
          p = (x, y)
          q = (x + dx, y + dy)

          if not in_box(B, q):                                       continue
          if (p == s) or (p == t) or (q == s) or (q == t):           continue
          if (path_excess(B, s, p) + path_excess(B, q, t)) != box_ex: continue

          d = ( abs(q[0] - t[0]) + abs(q[1] - t[1]) +
                abs(p[0] - t[0]) + abs(p[1] - t[1]) )
          pairs.append( (d, p, q) )
  pairs.sort(key = lambda e: e[0])

  ctx.exact_calls += 1
  for (_, p, q) in pairs:
    sol = zzn_optimized.solve(zzn.Instance(B.h, B.w, rc(B, s), rc(B, p), rc(B, q), rc(B, t)))
    if sol is None: continue

    ctx.push_rc(B, sol[0])
    ctx.push_rc(B, sol[1])
    return True
  return False


# A 3 x L strip (L odd) with one endpoint in the middle of a short end and
# the other next to it. Its only solutions have the diagonal step at an
# endpoint, which exact_diag_path excludes. Built directly (Lemma "strip3"),
# in a frame with u across the strip and v along it, from (1,0) to (1,1):
#
#   (1,0) (2,0), along the far column to (2,L-1), snake back through columns
#   0 and 1 to row 2, then (0,1) (0,0) and the diagonal step to (1,1).
#
def strip3_path(ctx, B, s, t):
  for F in box_frames(B):
    if (F.w != 3) or ((F.h % 2) == 0): continue

    ls  = frame_uv(F, s)
    lt  = frame_uv(F, t)
    fwd = ( (ls == (1, 0)) and (lt == (1, 1)) )
    rev = ( (lt == (1, 0)) and (ls == (1, 1)) )
    if (not fwd) and (not rev): continue

    L   = F.h
    loc = [ (1, 0), (2, 0) ]
    for v in range(1, L): loc.append( (2, v) )
    for v in range(L - 1, 1, -1):
      if ((L - 1 - v) % 2) == 0: loc += [ (1, v), (0, v) ]
      else:                      loc += [ (0, v), (1, v) ]
    loc += [ (0, 1), (0, 0), (1, 1) ]

    if not fwd: loc.reverse()
    for (u, v) in loc:
      c = frame_pt(F, u, v)
      ctx.push(c[0], c[1])
    return True
  return False


# The non-recursive solvers for box B, steps 5 and 6. With limit set (inside
# the recursion), the exact solver with a diagonal step only runs on small or
# narrow boxes, since it may try many pairs.
#
def nonrec_path(ctx, B, s, t, need_diag, limit):
  if not need_diag: return exact_path(ctx, B, s, t)

  if (B.w == 3) or (B.h == 3):
    if strip3_path(ctx, B, s, t): return True
  if ( limit and
       ((B.w * B.h) > DIAG_MAX_AREA) and
       (min(B.w, B.h) > DIAG_NARROW) ):
    return False
  return exact_diag_path(ctx, B, s, t)

#----------------------------------------------------------------------------
# Recursion
#----------------------------------------------------------------------------

# Append a path from s to t covering box B. Returns True, or False having
# appended nothing. Failures are cached (unless the budget cut them short).
#
def gen(ctx, B, s, t):
  key   = (B, s, t)
  start = len(ctx.ox)

  if key in ctx.fail: return False

  if gen_uncached(ctx, B, s, t): return True
  ctx.reset(start)
  if not ctx.budget_hit: ctx.fail.add(key)
  return False


def gen_uncached(ctx, B, s, t):
  need_diag = not compatible(B, s, t)

  ctx.calls += 1
  if ctx.calls > ctx.call_limit:
    ctx.budget_hit = True
    return False

  if (B.w * B.h) == 1:
    if s != t: return False
    ctx.push(s[0], s[1])
    return True
  if s == t:                                       return False
  if (not need_diag) and (not ips_ok(B, s, t)):    return False
  if need_diag and (not diag_count_ok(B, s, t)):   return False

  if (B.w == 1) or (B.h == 1):
    if need_diag: return False
    line_path(ctx, s, t)
    return True

  frames = frames_by_score(B, s, t)
  F      = frames[0]
  base   = gilbert_template(F)
  saved  = ctx.strict_left
  outer  = ctx.local_limit

  base.canonical = ( ((F.px, F.py) == s) and (frame_pt(F, F.w - 1, 0) == t) )

  # Steps 1 and 3 for one frame: its Gilbert template, the other kind, then
  # moved cuts of both. Each list is built only when needed, since the
  # Gilbert template usually works outright.
  #
  def line_with_moves(Fr, strict):
    if ctx.calls > ctx.local_limit: return False

    T = ( base if (Fr is F) else gilbert_template(Fr) )
    U = flipped_template(Fr, T)

    tries = [ lambda: [T],
              lambda: ( [] if (U is None) else [U] ),
              lambda: moved_templates(Fr, T, s, t),
              lambda: ( [] if (U is None) else moved_templates(Fr, U, s, t) ) ]

    for make in tries:
      for tmpl in make():
        if ctx.calls > ctx.local_limit: break
        if try_template(ctx, Fr, tmpl, s, t, need_diag, "line", strict): return True
        if ctx.budget_hit:                                               return False
      if ctx.calls > ctx.local_limit: return False
    return False

  # Steps 1-3.
  #
  def round_search(strict):
    if line_with_moves(F, strict):                                         return True
    if ctx.budget_hit:                                                     return False
    if try_template(ctx, F, base, s, t, need_diag, "loop_rec", strict):    return True
    if ctx.budget_hit:                                                     return False
    for Fr in frames[1:]:
      if line_with_moves(Fr, strict): return True
      if ctx.budget_hit:              return False
    return False

  # Two rounds, strict then relaxed. Boxes 3 or less across skip the strict
  # round, since long runs are forced there, and so does everything once the
  # strict budget is spent.
  #
  first = ( 1 if ((min(B.w, B.h) <= 3) or (ctx.calls > ctx.strict_limit)) else 0 )
  found = False
  ctx.local_limit = min(outer, ctx.calls + LOCAL_BUDGET + (LOCAL_PER_CELL * B.w * B.h))

  rnd = first
  while (rnd < 2) and (not found) and (not ctx.budget_hit) and (ctx.calls <= ctx.local_limit):
    ctx.strict_left = STRICT_TRIES
    found           = round_search(rnd == 0)
    rnd            += 1

  cut             = (ctx.calls > ctx.local_limit)
  ctx.strict_left = saved
  ctx.local_limit = outer
  if found:          return True
  if ctx.budget_hit: return False

  # Step 4, loops with the ZZN solver, catalogue-filtered then exact. If the
  # local budget cut steps 1-3 short, the Gilbert template and its moved cuts
  # are tried around it, as the plain search that needs no extended options.
  #
  if cut and try_template(ctx, F, base, s, t, need_diag, "line", False): return True
  if ctx.budget_hit:                                                      return False
  if try_template(ctx, F, base, s, t, need_diag, "loop_cat", False):      return True
  if ctx.budget_hit:                                                      return False
  if try_template(ctx, F, base, s, t, need_diag, "loop_zzn", False):      return True
  if ctx.budget_hit:                                                      return False
  if cut:
    for tmpl in moved_templates(F, base, s, t):
      if try_template(ctx, F, tmpl, s, t, need_diag, "line", False): return True
      if ctx.budget_hit:                                             return False

  # Steps 5 and 6.
  #
  return nonrec_path(ctx, B, s, t, need_diag, True)

#----------------------------------------------------------------------------
# Top level
#----------------------------------------------------------------------------

# Check a path given as coordinate lists: correct endpoints, every cell
# exactly once, unit steps except for exactly the required number of
# diagonal steps. Returns None, or what is wrong.
#
def verify(w, h, s, t, xs, ys, need_diag):
  seen  = bytearray(w * h)
  n     = len(xs)
  ndiag = 0

  if n != (w * h):               return "path has %d cells, expected %d" % (n, w * h)
  if (xs[0], ys[0]) != s:         return "path starts at the wrong cell"
  if (xs[-1], ys[-1]) != t:       return "path ends at the wrong cell"

  for i in range(n):
    x = xs[i]
    y = ys[i]

    if not ((0 <= x < w) and (0 <= y < h)): return "cell outside the grid"
    if seen[(y * w) + x]:                   return "cell (%d,%d) used twice" % (x, y)
    seen[(y * w) + x] = 1

    if i > 0:
      ax = abs(x - xs[i - 1])
      ay = abs(y - ys[i - 1])

      if   (ax + ay) == 1:            continue
      elif (ax == 1) and (ay == 1):   ndiag += 1
      else:                           return "non-adjacent step at index %d" % i

  if ndiag != ( 1 if need_diag else 0 ): return "%d diagonal steps" % ndiag
  return None


# The st-Gilbert curve on a w x h rectangle from (sx,sy) to (tx,ty). See the
# header for the result.
#
def stgilbert(w, h, sx, sy, tx, ty):
  B = Box(0, 0, w, h)
  s = (sx, sy)
  t = (tx, ty)

  if (w < 1) or (h < 1):                 return { "status": "error", "reason": "empty rectangle" }
  if (not in_box(B, s)) or (not in_box(B, t)): return { "status": "error", "reason": "endpoint outside the rectangle" }

  need_diag = not compatible(B, s, t)

  # Proven infeasible: s = t, IPS rejection, a diagonal step in a single row
  # or column, or the color count.
  #
  if (s == t) and ((w * h) > 1):                 return { "status": "infeasible", "reason": "start and end are the same cell" }
  if (not need_diag) and (not ips_ok(B, s, t)):  return { "status": "infeasible", "reason": "no orthogonal path (IPS)" }
  if need_diag and ((w == 1) or (h == 1)):       return { "status": "infeasible", "reason": "no path in a single row or column" }
  if need_diag and (not diag_count_ok(B, s, t)): return { "status": "infeasible", "reason": "both endpoints off the corner color of an odd rectangle" }

  ctx      = Ctx(w, h)
  fallback = False

  # If the search fails, the non-recursive solvers on the whole rectangle,
  # without the size limit.
  #
  ok = gen(ctx, B, s, t)
  if not ok:
    ctx.reset(0)
    fallback = True
    ok       = nonrec_path(ctx, B, s, t, need_diag, False)

  stats = { "calls": ctx.calls, "zzn_calls": ctx.zzn_calls, "exact_calls": ctx.exact_calls,
            "budget_hit": ctx.budget_hit, "fallback": fallback }
  if not ok:
    return { "status": "error", "reason": "no path found (not a proof of infeasibility)", "stats": stats }

  bad = verify(w, h, s, t, ctx.ox, ctx.oy, need_diag)
  if bad is not None: raise RuntimeError("internal error, invalid path: " + bad)

  return { "status": "ok", "path": list(zip(ctx.ox, ctx.oy)), "stats": stats }

#----------------------------------------------------------------------------
# Command line
#----------------------------------------------------------------------------

# One batch line: status, and for a path its length, diagonal count and an
# FNV-1a hash of its "x y\n" lines (for comparing implementations).
#
def batch_line(v):
  r = stgilbert(*v)
  if r["status"] != "ok": return r["status"] + ": " + r["reason"]

  hsh   = 2166136261
  ndiag = 0
  path  = r["path"]
  for i, (x, y) in enumerate(path):
    if (i > 0) and (abs(x - path[i - 1][0]) == 1) and (abs(y - path[i - 1][1]) == 1): ndiag += 1
    for ch in ("%d %d\n" % (x, y)).encode():
      hsh = ((hsh ^ ch) * 16777619) & 0xffffffff
  return "ok %d %d %08x%s" % (len(path), ndiag, hsh, ( " fallback" if r["stats"]["fallback"] else "" ))


def main(argv):
  sys.setrecursionlimit(100000)

  if len(argv) == 7:
    r = stgilbert(*[ int(a) for a in argv[1:] ])
    if r["status"] != "ok":
      sys.stderr.write(r["status"] + ": " + r["reason"] + "\n")
      return 2
    sys.stdout.write("".join("%d %d\n" % q for q in r["path"]))
    return 0
  if len(argv) != 1:
    sys.stderr.write("usage: python3 stgilbert.py w h sx sy tx ty\n   or: python3 stgilbert.py < instances.txt\n")
    return 1

  for ln in sys.stdin:
    f = ln.split()
    if len(f) != 6: continue
    print(batch_line([ int(a) for a in f ]), flush = True)
  return 0


if __name__ == "__main__":
  sys.exit(main(sys.argv))
