# A provable st-Gilbert construction (design v0)

> **Historical design note (2026-11-25, pre-Lean):** Early exploratory prototype (`provable/design.js`) superseded by the formally proved `v5_stable` construction in `lean/StGilbert/` and documented in `docs/ALGORITHM.md`.

Status 2026-11-25: implemented in `provable/design.js`. The closure lemma has been
tested by computer, as described under Results. Nothing is proved.

Goal: for a w x h rectangle and endpoints s, t that IPS accepts, a deterministic
construction (no search, no budgets) of a Hamiltonian path s -> t, with
Lean-provable bounds on
- the longest straight run, and
- the worst-case L2 dilation D = max over i < j of |p_i - p_j|^2 / (j - i + 1),
  bounded by C * max(1, w/h, h/w). (Hausdorff dimension is the wrong measure: a
  finite path has dimension 0, any space-filling limit fills the rectangle.)

## Terms

- box: an axis-aligned rectangle of cells.
- job: what a box must contain.
  - one-path job (a -> b): one path from a to b covering the box.
  - two-path job (a1 -> b1, a2 -> b2): two disjoint paths covering the box,
    a two-colour Zig-Zag Numberlink (k = 2 ZZN) instance.
- port: an endpoint of a box's job: s, t, or a junction cell on the box's border.
- junction: two adjacent cells on opposite sides of a cut; the path crosses the
  cut there.
- leaf: a box whose long side is at most LEAF_MAX (11 in all tests), solved
  directly.

## Feasibility facts used (known, Lean-proved)

- One-path job, both sides at least 4: feasible iff colour compatible.
  `IsForbidden` is `False` once both sides are at least 4
  (GridHam2D-palomar/GridHam/Defs.lean:152-156); `ips_characterization`
  (GridHam/Main.lean:20) gives feasible iff acceptable.
- Two-path job, any size: decided exactly by `solvableB` (`solvableB_iff`,
  ~/git/github/zzyzek/R2K2ZZN/proof/ZZN/Thin/Decide.lean:26). `solvableB` is
  `!fires3` when both sides are at least 11 and the plug DP `thinBF` otherwise
  (ZZN/Statement.lean:763). `passes_iff_solvable` (ZZN/Main.lean:23) is the
  both-sides-at-least-11 case. `fires3` (ZZN/Statement.lean:377) is the OR of
  parity, T1 (all four ports on the border, colours alternating), T2, L1, L6, the
  corner-frame entries and the R test `effAlt3`.
  Not checked in Lean: that away from corners and with the four ports apart only
  parity and the border-alternation tests (T1, `effAlt3`) can fire. That reading
  comes from the docs (docs/ALGORITHM.md section 3), which may be stale.

## Algorithm (as implemented, provable/design.js)

Parameters (design.js:43-50): MIN_SIDE 4, MAX_ASPECT 3, window 1/8 of the side,
LEAF_MAX 11 and LOOKAHEAD 1 (set by environment; all results below use these).

At each box with a job:

1. Leaf (long side at most LEAF_MAX, design.js:61): solve it directly
   (design.js:417-432). One-path leaves use either the snake-like IPS construction
   of the R2K2ZZN JS library (`LEAF_SOLVER=ips`) or the st-Gilbert reference
   search (`LEAF_SOLVER=stgilbert`, Gilbert-like). Two-path leaves use the
   library's plug DP. For a proof these become a fixed table.
2. Otherwise list the candidate cuts (`cuts_of`, design.js:78-98): across the long
   side first, then the short side, at positions within max(1, floor(side/8)) of
   the middle, nearest the middle first. Both children must keep both sides at
   least 4 and aspect at most 3.
3. For each cut, route the job's pieces (`route`, design.js:222-276):
   - a piece with ends on both sides crosses once, through one junction;
   - a piece with both ends on one side stays there;
   - if one side would get no piece, one piece detours into it through two
     junctions;
   - each child may hold at most two pieces.
   Junction positions tried (design.js:117-145): all of them on cuts of at most
   24 cells; on longer cuts those within 3 of the ends, of the middle, and of the
   ports' positions along the cut.
4. Score every candidate (design.js:344-351), lower first:
   (two-path children, two-path grandchildren the children's own cuts cannot
   avoid, cut offset from the middle, long side first, junction distance from the
   cut's ends).
5. Take the first candidate in score order that is valid (design.js:365-402):
   each child's job is feasible (one path: IPS port of the Lean `IsAcceptable`,
   provable/ips.js; two paths: `decide` of the GitHub R2K2ZZN JS library, not
   Lean), and each child is a leaf or has a candidate whose children are feasible
   and splittable (LOOKAHEAD 1). No backtracking: the choice is never revisited.
   If no candidate is valid the run stops with status "stuck".
6. Recurse into both children and concatenate the pieces. The final path is
   checked cell by cell (`check_path`, design.js:474-486).

The closure lemma is the statement that step 5 never stops with "stuck".

## Results (2026-11-25)

Exhaustive: every IPS-accepted ordered pair (s, t) of each rectangle, snake-like
leaves.

| rectangle | pairs | stuck |
|---|---|---|
| 12x12 | 10 368 | 0 |
| 13x11 | 5 112 | 0 |
| 15x15 | 12 656 | 0 |
| 16x12 | 18 432 | 0 |
| 16x16 | 32 768 | 0 |
| 17x12 | 20 808 | 0 |
| 20x14 | 39 200 | 0 |
| 21x13 | 18 632 | 0 |
| 24x12 | 41 472 | 0 |
| 24x16 | 73 728 | 0 |
| total | 273 176 | 0 |

These rectangles give trees of depth at most 3, so the exhaustive runs cover only
the top levels of the recursion.

Sampled: 40 pairs each, half with t within distance 3 of s.

| rectangle | leaves | stuck | longest run | D (index gap <= 4096) | two-path boxes per depth (non-leaf; long side >= 24) |
|---|---|---|---|---|---|
| 255x255 | snake | 0 | 20 | 18.05 | 6; not measured |
| 256x256 | snake | 0 | 20 | 18.05 | 3; not measured |
| 300x200 | snake | 0 | 22 | 20.05 | 6; not measured |
| 512x384 | snake | 0 | 22 | 20.05 | 2; not measured |
| 256x256 | Gilbert-like | 0 | 11 | 10.81 | 3; 3 |
| 512x512 (20 pairs) | Gilbert-like | 0 | 12 | 10.24 | 4; 2 |
| 1024x768 (5 pairs) | Gilbert-like | 0 | 12 | 10.23 | 2; 2 |

The box tree does not depend on the leaf solver, so the leaf solver changes only
the runs and D, not closure. Snake leaves line up across leaf boundaries and give
runs as long as a box side. Raw data: provable/results/*.jsonl, table by
provable/summarize.py.

## Open

1. Closure lemma: computer evidence only. Large boxes were sampled (225 instances),
   not enumerated.
2. Two-path feasibility comes from the JS library's `decide`, not from Lean. A
   wrong "feasible" would show as a leaf-solver failure or an invalid path; none
   occurred.
3. Runs: the run theorem below needs every leaf solution to have runs below 4. The
   Gilbert-like leaves give runs up to 12. Whether a leaf table with runs below 4
   exists is unknown, and a different run argument may be needed.
4. Dilation: the argument needs a bounded number of two-path boxes per scale. Seen
   so far: at most 3 per depth among boxes with long side at least 24, at most 6
   when smaller non-leaf boxes are counted. D for large instances is measured only
   over index gaps up to 4096.

## What follows if the closure lemma holds

- Correctness: feasibility of every leaf job, the leaf table, and the junction
  gluing.
- Dilation: at the scale where boxes have area about L, a stretch of L consecutive
  cells meets O(1) one-path boxes (each is a single interval as long as its area)
  and a bounded number of intervals of two-path boxes; consecutive boxes touch,
  each has diameter O(sqrt L). So |p_i - p_j|^2 <= C (j - i + 1). C depends on the
  window and on the leaf table.
- Runs: if every leaf solution has runs at most r and r < 4 (the least leaf side),
  a straight run cannot cross a whole leaf, so every run lies in at most two
  leaves: run <= 2r.

## Lean decomposition

- Reuse: GridHam2D (IPS, one-path), R2K2ZZN (`solvableB`, `solveZZN` sound and
  complete, two-path).
- New:
  - closure lemma: for large boxes, a reduction to finitely many classes of port
    positions (only distances below the window and parities matter there); for
    small boxes, kernel-checked enumeration;
  - leaf table as kernel-checked certificates;
  - generic dilation theorem for recursions with bounded two-path boxes per scale;
  - run theorem.
