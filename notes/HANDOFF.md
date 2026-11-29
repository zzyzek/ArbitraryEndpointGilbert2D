# Handoff: st-Gilbert (`v5_stable`, state 2026-11-29)

Algorithm specification: [`docs/ALGORITHM.md`](../docs/ALGORITHM.md) (offline HTML: [`docs/ALGORITHM.html`](../docs/ALGORITHM.html), rebuild via `docs/build.sh`).
Top-level overview: [`README.md`](../README.md). Legacy Oct-2026 ZZN docs: [`notes/legacy-zzn.md`](legacy-zzn.md).

## What is proved (Lean, `lean/`)

Main theorem `stgFull_main` (`lean/StGilbert/FullMain.lean`). For every box `B`
and distinct cells `s`, `t` of it:

1. a Hamiltonian path from `s` to `t` exists iff `IpsAcc B s t` (colour
   compatible and, for a side at most 3, not a forbidden case of Itai,
   Papadimitriou and Szwarcfiter);
2. then `stgFull B s t` is one (computable);
3. both sides at least 4: every straight run has at most 42 cells (`RunLE 41`);
4. every segment `S` with ends `x`, `y`, `u` the short side:
   `u · |x − y|² ≤ (94 u + 197 (w + h)) · |S|`, i.e. Euclidean dilation at most
   `94 + 197 (1 + aspect)`.

Under it:
- `stgPath_main` (`StgMain.lean`): sides >= 4, aspect <= 9/4: runs <= 42 cells
  (rules paths `stgRules` <= 22 cells; `stPath` <= 12 cells; `onePath` <= 17
  cells), `|x − y|² ≤ 56 |S|` (corner jobs `stPath_dil_euclid`: `<= 32 |S|`;
  one-interior `onePath_dil`: `<= 44 |S|`; W two-path: `<= 45 |S|`).
- `stgAll_main` (`LongMain.lean`): short side >= 20, any aspect: runs <= 24
  cells (`RunLE 23`), the dilation bound of item 4.
- `stgAny_main` (`NarrowMain.lean`): sides >= 4, any aspect: runs <= 42 cells
  (`narrowPath_runs`: <= 41 cells), same dilation bound.
- Turn density / average straight-run bounds (`AvgRun.lean`):
  - `stPath_turns`: `5 * turns ≥ 2 * (|P| - 1)` (>= 40% turns, avg run < 3.5 cells);
  - `onePath_turns`: `10 * turns ≥ 3 * (|P| - 1)` (>= 30% turns, avg run < 4.33 cells);
  - `stgAll_turns` (also `tCan_turns`, `stgRules_turns`, `stgPath_turns`,
    `longPath_turns`): `4 * turns ≥ |P| - 1` (>= 25% turns, avg run < 5.0 cells);
  - `excTile_turns`: `6 * turns ≥ |P| - 1` (>= 16.7% turns, avg run < 7.0 cells).
- Exact 2D Hilbert curve identity (`Hilbert.lean`):
  - `stgFull_hilbert`: for every `k ≥ 2`, `stgFull (boxO (2^k) (2^k)) (0, 0) (2^k - 1, 0) = hilbert2D k`.

Axioms: `propext`, `Classical.choice`, `Quot.sound` (verified on all 11 main
theorems). Full `lake build StGilbert` without warnings, no `sorry`. Kernel
checks are `decide +kernel` (no `native_decide`).

Not verified in Lean: running time of `stgFull`; that the reference
implementations equal the Lean definitions (tied only by test vectors);
runs for boxes with a side at most 3 (they can force runs as long as the box).

## Reference implementations (`ref/`)

`ref/js`, `ref/python`, `ref/c`: transcriptions of the `v5_stable` Lean
definitions (`Corner.lean` Hilbert Kind-3 U-turn `case3`, `One.lean` middle-out
and L-split-first ordering `sCandsOrd`/`zCandsOrd` + `Inv1` shortcut in `sStep`,
`Two.lean` smooth axis ordering `wYFirst`/`wCandsOrd`, `TwoT.lean` 6-pass
centered/zoom-prioritized `tCandsOrd`, `Path.lean` `Inv1` shortcut in
`stgRules`, `Narrow.lean` tiled crinkly excursions `excTile`).
`ref/test/run_all.sh` checks all three against freshly regenerated Lean vectors
(33 504 paths, 1 852 unit results; all 0 diff across C, JS, and Python).
`ref/test/measure.c`: sampled runs and dilation. `ref/test/runs_all.c`: longest
runs over all end pairs of small boxes / random narrow long boxes.

## How to build and check

Always cap memory (the desktop app was OOM-killed once by an uncapped job):

    cd ~/claude/stgilbert/lean
    systemd-run --user --scope -q -p MemoryMax=6G -p MemorySwapMax=0 lake build

Build one module at a time (`lake build StGilbert.X`) when many are stale.
Exit codes: capture `$?`; an OOM kill is silent. Axioms: a scratch file with
`import StGilbert` and `#print axioms StGilbert.stgFull_main`. A from-scratch
build includes kernel checks of a few minutes each (`OneExist`, `TwoFin*`,
`RunsWChk0/1` about 3 min each).

## Work of 2026-11-28 (this session)

Method, reasons for the old constants, ideas and log: `notes/constants-plan.md`.
Technical entries: end of `notes/lean-status.md`.

- Runs 74 -> 56 cells: kernel check that every stored W cover has blocks of
  at most 8 moves (`RunsWDef`, `RunsWChk0/1`, `RunsWAll`, generator
  `provable/gen_wruns.js`).
- Runs 56 -> 43 cells: one-interior last block 18 (was a loose 27).
- Dilation tightened directly in Euclidean metric (`d2sq`), near-square
  1390 -> 56 (`< 10×` 2D Hilbert's `6`), corner 1088 -> 32, one-interior
  1380 -> 44, all boxes `2764 + 696 (1 + aspect)` -> `94 + 197 (1 + aspect)`:
  - Replaced L1 `d1` invariants with squared Euclidean `d2sq` and vector
    Cauchy–Schwarz (`cs2_vec`, `cs2m_vec`), eliminating the 2× L1²/L2² penalty
    and replacing quadratic `JoinOK` slack with tight `+1`/`+2` junction terms
    (`d2sq_join1`, `d2sq_join2`, `d2sq_join2_m`).
  - Kernel-checked all 1576 `tab1` and 160 `tab2` corner leaves (`PreB 15`,
    `SufB 15`, `SegB 32`) plus the `case2b` small-strip branch (`c2bLeafCheck_ok`),
    removing the old 363-cell trivial base-case bottleneck (`362 -> 15`).
  - Tightened box diameter fatness (`d2sq_box_le` using `(w-1)² + (h-1)²`),
    weighted long-box merge thresholds (`lsGo_fat_wide` removes the 3× wide
    multiplier: `174 -> 60`), and direct near-square T join (`56`).

## Where the constants come from now

- Corner (`Dil.lean`): `PreB 15`, `SufB 15`, `SegB 32` (`15 + 15 + 2 = 32` across
  two-piece joins; kernel-checked leaves + `case1`/`case2a`/`case2b`/`case3`).
- One-interior (`DilOne.lean`): `Z1` end-to-end `SegLE 10`, suffix `15`, prefix
  `27` (`S` zoom joins `Z1` + `C` + `C`: `10 + 15 + 2 = 27` / box bound on long
  prefixes), segments `44` (`27 + 15 + 2 = 44`).
- Two-path W & T (`DilTwo.lean`): W pieces `PreB/SufB 28`, `SegB 45`; T joins
  (aspect <= 9/4) `SegB 56` (`27 + 27 + 2 = 56` for `tSep`, `28 + 26 + 2 = 56`
  for `tZoom` / `tUturn` with box-ratio bounds).
- General / long boxes (`DilDens.lean`, `DilLong.lean`, `LongMain.lean`):
  `fatD_dil` gives `u term = 2 * 45 + 4 = 94`; `longPath_fat` uses density
  `60 m + 18 <= min` (rings `28 m + 12`, `lsGo_fat` `56 m + 26`, `lsGo_fat_wide`
  `60 m + 18` for `m >= 2`), giving `197` width coefficient (`2 u <= 197 m` for
  `u >= 138`, trivial `137 (w + h) <= 197 (w + h)` for `u < 138`).
- Runs 42: box-size bounds (`rbp_box`) on boxes with a side below 20 (narrow
  end/core blocks, near-square small boxes possibly via the IPS fallback).

## Measured (`v5_stable` C reference, not proof)

- `ref/test/measure.c` (40 random acceptable end pairs per box, seed 7):
  - Near-square (`12x12`..`64x64`): max run 6–8 cells (64x64: 6 cells, was 12),
    max dilation 6.05–10.03 (64x64: 9.12, was 13.0).
  - Long boxes (`20x46`..`40x200`): max run 6–8 cells (was 10–13), max dilation
    9.46–22.22.
  - Narrow long boxes (`5x50`, `10x100`, `19x80`): max run 8–9 cells (`19x80`:
    8 cells, was 19), max dilation 13.34–23.54 (`10x100`: 21.07, was 50.5;
    `19x80`: 13.34, was 41.1).
- Average straight-run length / turn density (40 random pairs per box, seed 7):
  - Boxes `>= 12x12`, long boxes, and narrow strips `>= 10x100`: mean average run
    2.26–2.34 cells, mean turn density 74.8%–79.2% (2D Hilbert curve: 2.333
    cells / 75% turns).
- Exact 2D Hilbert spot check verified in JS for `N = 4, 8, 16, 32, 64`.

## Next steps (estimates, not checked in Lean)

1. Runs below 42: a run bound for `ipsBox` paths (GridHam `ipsPath`) or for
   small-box rule paths (`stgRules` already proves `<= 22` cells; `longPath`
   proves `<= 24` cells; `42` comes from `rbp_box` on `ipsBox` / narrow end
   blocks).
2. Further tightening of long-box width coefficient `197` (currently set by
   the `longPath_fat` density step `60 m + 18 <= min`).
3. Running time of `stgFull`: not started.

## Gotchas

- `omega` blows up on big contexts with many implications or `≠`; split
  into small lemmas, `clear * -`.
- One big `decide +kernel` over many shapes OOMs; one theorem per chunk.
- Stage only your own files; never `git commit -a`.
- The repo is the user's copy under `~/claude`; commit as `z <z@z>`, no push.
- `provable/c/narrow` is an untracked old binary (not part of the work).
