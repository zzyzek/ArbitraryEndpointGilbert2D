# Lowering the proved constants: method, block, ideas, plan

> **Historical worklog (2026-11-28, L1 phase):** Superseded by the `v5_stable` upgrade and direct Euclidean (`d2sq`) dilation rewrite. Current proved bounds: runs `≤ 12` (corner), `≤ 17` (one-interior), `≤ 22` (`stgRules`), `≤ 24` (`stgAll`), `≤ 42` (`stgFull`, sides `≥ 4`); Euclidean dilation `≤ 32` (corner), `≤ 44` (one-interior), `≤ 56` (near-square `≤ 9/4`), `≤ 94 + 197(1 + aspect)` (all boxes). See `notes/HANDOFF.md`, `notes/lean-status.md`, and `docs/ALGORITHM.md`.

Started 2026-11-28. Labels: **proved** (Lean, built), **measured** (code on
samples, not proof), **estimate** (arithmetic on the proof's inequalities,
not checked in Lean).

## Current bounds (proved, `stgFull_main` and the theorems under it)

- Straight runs, both sides >= 4: at most 43 cells (`RunLE 42`); short side
  >= 20: 38 cells (`stgAll_main`, `RunLE 37`).
- Dilation, L1 or Euclidean squared: `u |x - y|^2 <= (48618 u + 2352 (w + h)) |S|`;
  aspect <= 9/4: `|x - y|^2 <= 10100 |S|` (`stgPath_main`).
- Measured on sampled rule paths: runs <= 13 cells (sides >= 20), 19 (19 x 80);
  dilation (L1 squared over length) <= 14.1 near-square, <= about 50 long.

## Method (how every bound is proved)

Each piece of the construction carries an invariant: block bounds
`RBP p r q c` for runs (first, every, last block, length when constant);
`PreB C`, `SufB C`, `SegB D`, end bound `SegLE κ` and fatness `DiamLE κ` for
dilation. A join lemma gives the invariant of `P ++ Q` from those of `P`
and `Q`. Leaves and corner jobs are the base. Recursive steps need a fixed
point: the bound of a composed piece must be at most the bound assumed for
its parts.

## Why the dilation constants are large (the block)

1. **Multiplicative joins.** The join lemmas bound a segment across k
   junctions by (k + 1) times the largest part constant plus a term:
   `seg_join` `3C + 2`, `seg_join3` `4C + 52`, `seg_join4` `5C + 100`,
   `pre_after_end` `max (3κ + 3) (3 CF)`, `pre_chain` `max (4κ + 64) (4 CF)`,
   `fatD_dil` `3 (C + 2)`. They come from `(a + b + c)^2 <= 3 (a^2 + b^2 + c^2)`
   type steps, which charge every part the full constant. There are about
   four levels (corner -> one-interior prefix -> segment -> T / long), so
   the factors multiply: 400 -> 2000 -> 8100 -> 10100 -> 48618.
2. **Loose base facts.** `diam_box` proves `(d + 1)^2 <= 6 area` and states
   12. The corner prefix 400 is set by the base case "any path of at most 401
   cells" in `Dil.lean`, not by the recursion's fixed point.
3. **Fixed points of recursive appends.** A prefix through a fat piece of
   fatness κ into a piece at most ρ times as long needs
   `C >= κ (√ρ + √(ρ + 1))^2` (`num_fat`, optimal for its inputs). With
   κ = 12, ρ = 9: 456. This part is tied to the rule geometry (ρ = 9: zoom
   outer parts are at least a ninth of their box).
4. Measured values are far lower because the worst cases of the parts do
   not line up in real paths; a compositional proof assumes they do.

## Ideas to get around it

A. **Additive joins (Cauchy-Schwarz).** If `a_i^2 <= A_i m_i` then
   `(Σ a_i)^2 <= (Σ A_i)(Σ m_i)`. A segment across junctions is then bounded
   by the *sum* of its parts' constants, and whole fat pieces in the middle
   add only their fatness (6), not the prefix constant. Junction steps
   (+1 each) cost `(√(Σ A_i) + k)^2` instead of `Σ A_i`. Affects
   `seg_join*`, `pre_after_end`, `pre_chain`, `num_gen`, `fatD_dil`.
B. **Fatness 6 instead of 12** (`diam_box` already proves 6). Lowers the
   fixed point of idea 3 to 228 and the end bound κ.
C. **Corner base case.** Lower the corner prefix 400 toward the recursion's
   fixed point (`κ = 6`, ratio 6: about 156): either prove the corner cuts
   for boxes of 157 to 401 cells (`big_h` currently needs 12 <= h), or
   kernel-check prefix and suffix bounds of `stPath` on the boxes up to 401
   cells.
D. **Rule geometry** (ρ = 9, ring scale 1/48, long nesting 294): only by
   changing the rules or sharper merge lemmas; later, after A to C.

## Expected effect (estimate)

- After A + B (corner 400 / 1202 unchanged): end κ about 228, one-interior
  prefix C about 740 (`pre_chain`: `(√(228 + 6 + 400) + 2)^2`), segments
  about 1650, T about 1750. Near-square dilation 10100 -> about 1750.
- After C as well (corner prefix about 160): C about 470, T about 1150.
- Long boxes: the `48618 u` term scales with the two-path segment bound
  (16204 = 2 · 8100 + 4) and `fatD_dil`'s factor 3; with A it should drop by
  a similar factor. The `2352 (w + h)` term needs D.

## Runs: block and ideas

- The 43 cells are box-size bounds (`rbp_box`) on boxes with a side below
  20: narrow end and core blocks (`rbp_three`, `rbp_small`), and
  near-square small boxes, where `stgPath` may be the `ipsBox` fallback.
- IPS paths peel two-column strips; a strip path runs along a whole column,
  so their runs can be as long as a box side. So the near-square bound may
  be attained by the fallback itself (unchecked).
- Plan: first measure the largest run of `stgFull` over **all** end pairs
  of all boxes with sides 4 to 19 (C reference implementation). If a
  fallback path attains long runs, the bound cannot drop without changing
  the fallback (an algorithm change: re-run reference vectors). If not, find
  which structure bounds them and prove that.

## Plan and order

1. Dilation A + B in `DilGen` / `DilOne` / `DilTwo` / `DilPath` (near-square
   10100), then `DilDens` / `DilLong` (long boxes). Build capped, axioms.
2. Dilation C (corner base).
3. Runs: measurement above, then proof or algorithm change.
4. Dilation D, running time.

## Log

- 2026-11-28, runs: 74 -> 56 cells (W table kernel check), 56 -> 43 cells
  (one-interior last block 18).
- 2026-11-28, dilation ideas A + B done (proved): near-square 10100 -> 1580;
  all boxes 48618 + 2352 (1 + aspect) -> 6292 + 1176 (1 + aspect). The
  estimate for near-square was about 1750. Also sharpened `fatD_dil`
  (3 -> 2 on the block term, 6 -> 2 on the width term) and the long
  threshold (u >= 882). Next: idea C (corner prefix 400, the largest term
  of the prefix bound 740).
- 2026-11-28, corner base 401 -> 363 cells (prefix 362): near-square
  1580 -> 1390, all boxes 6292 -> 5532 (u term). Going lower needs the rule-2b
  leaf branch (`case2b` with `cs <= 11`, `h <= 11`, reachable for boxes of 313
  to 362 cells with h = 11): it joins two short strip pieces to a large box
  with no length ratio, so `dil_append` does not apply. The recursion's fixed
  point (fatness 12, ratio 6) is about 312.
- 2026-11-28, long-box merges through the W path's suffix / prefix bound:
  merged blocks 2764 -> 2122, all boxes u term 5532 -> 4248.

## Next ideas (after the steps above)

E. **End bounds of blocks** in dense chains. `fatD_dil` charges the two end
   pieces of a segment (a suffix and a prefix of a block) the block's
   segment bound. Blocks that also carry prefix / suffix bounds (corner jobs
   362; merged blocks about 700 on the corner side, about 1800 on the W side)
   would give the u term `m (Es + Ep + 4)` instead of `2 m (C + 2)`.
   Estimate: 4248 -> about 3650. Needs a field in `BlkD` and its uses
   (14 sites in DilLong).
F. **Nesting 294** (sets 1176 = 4 · 294 on the width term): done
   2026-11-28, see the log (174, width term 696).
G. **Corner leaf branch** (case 2b with `cs <= 11`, `h <= 11`): would allow
   the corner base 313 cells (prefix 312), about 10% on everything.

## Runs: measured worst cases (2026-11-28, `ref/test/runs_all.c`, C reference)

- All ordered acceptable end pairs on all 464 boxes with a side below 20 and
  aspect <= 9/4 (27 320 640 paths): longest run 20 cells (9 x 20 and 20 x 9,
  along the long side); 239 boxes reach their short side.
- Narrow long boxes (short side 4 to 19, five lengths up to 200, 20000
  random pairs each): longest run = the short side (19 at most), from the
  snakes across the short side.
- Proved: 43 cells. So the proved bound is about twice the worst measured
  path on these boxes. Below about 37 a proof needs a run bound for the IPS
  fallback or for small-box rule paths (the rules' own block bound is 35 to
  36: T sep `17 + 1 + 17`).
- 2026-11-28, merge condition `m (DZ + 1 + 2c) <= 2c^2` (idea F): long
  fraction 294 -> 174, width term 1176 -> 696. All boxes now
  `4248 + 696 (1 + aspect)`.
- 2026-11-28, corner chains carry end bounds (`FatDE`, part of idea E):
  merged blocks 2122 -> 1380, all boxes u term 4248 -> 2764. Now
  `2764 + 696 (1 + aspect)`; the u term is `2 (D + 2)` with D = 1380 the
  one-interior / W segment bound, so it falls with the near-square
  constants.

