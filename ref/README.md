# stgFull: reference implementations (JavaScript, C, Python)

All paths below are relative to the repository root; the commands are run
from `ref/`. For the full algorithmic specification of `stgFull` (`v5_stable`),
see [`../docs/ALGORITHM.md`](../docs/ALGORITHM.md) (or [`../docs/ALGORITHM.html`](../docs/ALGORITHM.html)).

## What is computed

A **grid** (or **box**) `w × h` has the cells `(x, y)` with `0 ≤ x < w` and
`0 ≤ y < h`; two cells are adjacent when they differ by 1 in one coordinate.
A **Hamiltonian path** from `s` to `t` is a list of all `w · h` cells,
each once, starting at `s`, ending at `t`, consecutive cells adjacent.

`stgFull` is the function defined in `lean/StGilbert/FullMain.lean`. It
builds a Hamiltonian path by cutting the box into smaller boxes, solving
each, and joining the pieces at adjacent cells across the cuts, like the
Gilbert (generalized Hilbert) curve but between any two cells. Lean proves
about it (theorem `stgFull_main` in that file), for every box and any two
distinct cells `s`, `t`:

- A Hamiltonian path from `s` to `t` exists exactly when the problem is
  **acceptable** in the sense of Itai, Papadimitriou and Szwarcfiter
  ("Hamilton paths in grid graphs", SIAM J. Comput. 11, 1982; IPS below):
  colour the cells like a chessboard; if `w · h` is odd both ends must have
  the colour of `(0, 0)`, otherwise the ends must have different colours;
  for a side of at most 3 a short list of further cases is excluded
  (`GridHam.IsForbidden` in the `grid_ham` Lean package). When it is
  acceptable, `stgFull` returns such a path. Otherwise its output is not a
  Hamiltonian path.
- When both sides are at least 4 and the problem is acceptable, every
  **straight run** (consecutive cells of the path along one row or one
  column) has at most 42 cells (at most 24 cells when both sides are at least
  20, at most 17 cells for one-interior jobs, and at most 12 cells for corner
  jobs). Boxes with a side of at most 3 have no such bound (a `2 × n` box with
  both ends at one short side forces runs of `n` cells).
- For every box and acceptable problem, every **segment** `S` (consecutive
  cells of the path, `|S|` of them) whose ends are the cells `x` and `y`
  satisfies `u · |x − y|² ≤ (94 · u + 197 · (w + h)) · |S|`, where
  `u = min(w, h)` and `|x − y|²` is the squared Euclidean distance of the two
  cells (at most `56 · |S|` for aspect at most `9/4`, `44 · |S|` for
  one-interior jobs, and `32 · |S|` for corner jobs).
- **Turn density / average straight run** (`lean/StGilbert/AvgRun.lean`): at
  least 40% of moves are turns on corner jobs (`stPath`, avg run `< 3.5` cells),
  at least 30% on one-interior jobs (`onePath`, avg run `< 4.33` cells), at
  least 25% on all `stgAll` / `stgRules` / `longPath` paths (avg run `< 5.0`
  cells), and at least `1/6` on tiled narrow excursions (`excTile`, avg run
  `< 7.0` cells).
- **Exact 2D Hilbert identity** (`lean/StGilbert/Hilbert.lean`): on every
  power-of-two square `2^k × 2^k` (`k ≥ 2`) with endpoints `(0, 0)` and
  `(2^k − 1, 0)`, `stgFull` produces the exact classic 2D Hilbert curve.

## The implementations

There are three implementations: `js/stgfull.js`, `python/stgfull.py`, and
the C sources in `c/`. Each one transcribes the Lean definitions and keeps
their names (`stPath`, `onePath`, `wGo`, `tCan`, `stgPath`, `longPath`,
`narrowPath`, `ipsPath`, …). Lean's natural-number arithmetic is reproduced
exactly: subtraction stops at 0, and division rounds down. The proofs are
about the Lean definitions; that the implementations compute the same
function as Lean rests on the tests below, not on proof.

Each exposes `stgilbert`, which checks that `s`, `t` are distinct cells of
the grid and that the problem is acceptable, and then returns `stgFull`:

| Implementation | Call | Result |
|---|---|---|
| `js/stgfull.js` | `stgilbert(w, h, [sx, sy], [tx, ty])` | array of `[x, y]` from `s` to `t`; `[]` if there is no Hamiltonian path |
| `python/stgfull.py` | `stgilbert(w, h, (sx, sy), (tx, ty))` | list of `(x, y)`; `[]` if there is none |
| `c/stgfull.c`, `c/stgfull.h` | `int *stgilbert(int w, int h, int sx, int sy, int tx, int ty, int *len)` | `malloc`'d array `x0, y0, x1, y1, …` of `2 · len` ints, from `s` to `t`; `len = 0` if there is none; the caller frees it |

The C directory also holds the generated tables `c/stgfull_tables.c`, a
command line program `c/cli.c` and a `Makefile`. JS and Python read the
tables from `data/tables.json` next to their directory.

Command line: arguments `w h sx sy tx ty`; prints the path from `s` to `t`,
one `x y` line per cell, and nothing (exit code 0) if there is no
Hamiltonian path.

```
node js/stgfull.js 30 20 3 4 17 11
python3 python/stgfull.py 30 20 3 4 17 11
make -C c && ./c/stgfull 30 20 3 4 17 11
```

## Stored tables

For small boxes the construction uses stored paths: corner leaves (one path
between cells next to two corners), one-path leaves, two-path leaves (two
paths covering a box together), 20 763 stored two-path covers, and the 596
paths of the IPS base shapes (both sides at most 3, and `4 × 4`, `4 × 5`,
`5 × 4`). `data/tables.json` holds them. `tools/export_tables.py` writes it
by parsing the Lean source files `lean/StGilbert/*LeafData.lean` and the
prime table of the `grid_ham` package
(`lean/.lake/packages/grid_ham/GridHam/PrimeTable.lean`, present once
`lake` has fetched the dependencies; nothing needs to be built). A stored
path is a start cell and a **move word**: a string whose character `i` is
the `i`-th move, `0` = `x + 1`, `1` = `x − 1`, `2` = `y + 1`, `3` = `y − 1`;
moves past the end of the string are `0`. (In Lean the word is a number in
base 4 whose lowest digit is the first move.) `tools/tables_to_c.py`
generates `c/stgfull_tables.c` from the JSON.

```
python3 -I tools/export_tables.py ../lean data/tables.json
python3 -I tools/tables_to_c.py data/tables.json c/stgfull_tables.c
```

## Tests

`test/vectors/paths.txt` has one line per instance:
`w h sx sy tx ty len hash`, where `len` is the number of cells of the Lean
`stgFull` path and `hash` is `h ← (h · 1000003 + 65536 · x + y) mod
1000000007` over its cells in order, from `h = 0`. Instances (ordered pairs
`s`, `t`, all acceptable), 33 504 in all:

- 32 264: every acceptable pair on 21 small boxes: `1 × 6`, `6 × 1`,
  `2 × 6`, `3 × 6`, `3 × 7`, `7 × 3`, `4 × 4`, `4 × 5`, `5 × 5`, `4 × 9`,
  `4 × 10`, `10 × 4`, `5 × 12`, `6 × 6`, `6 × 14`, `7 × 7`, `7 × 16`,
  `8 × 8`, `9 × 9`, `9 × 21`, `11 × 11`;
- 400: 25 random pairs on each of 16 larger boxes: `20 × 46`, `46 × 20`,
  `21 × 50`, `24 × 60`, `30 × 70`, `40 × 95`, `20 × 200`, `25 × 25`,
  `32 × 32`, `40 × 40`, `19 × 45`, `15 × 80`, `8 × 100`, `12 × 30`,
  `20 × 30`, `30 × 45`;
- 750: 25 pairs on each of 30 boxes (`test/targeted.js` with seed 3: 16
  long boxes with short side 20 to 60, among them `20 × 300` and
  `60 × 137`; 5 boxes of aspect at most 9/4, `24 × 24`, `50 × 50`,
  `60 × 45`, `64 × 64`, `80 × 80`; 9 narrow boxes with short side 4 to 19,
  such as `4 × 20` and `17 × 200`),
  chosen to reach the parts for long boxes (`longPath`, short side at least
  20, aspect above 9/4) and narrow boxes (`narrowPath`, short side 4 to 19):
  in turn random ends, ends at most 4 rows apart along the long side, an end
  within one row and one column of a corner, both ends in the 10 rows next
  to the short side at `y = 0`;
- 90: pairs from a search for instances that run four branches of
  `Long.lean` and `Two.lean` that the others missed (the search script is
  not in the repository).

The instance lists were written by JS scripts and given to
`lean/test/Vectors.lean`, which printed these lines.

`test/vectors/units.txt` has 1852 results of two parts called directly,
made the same way by `lean/test/Units.lean`: `Two.tRun` on U-turn steps
(lines `T U V sx sy tx ty k1 k2 sw c r a`: a box `U × V`, the ends, the
frame and the cut positions of the step), and `Long.ringCan` (lines
`R U V sx sy tx ty`); each line ends with `none` or the length and hash of
the result.

```
./test/run_all.sh
```

builds the C programs and runs the checkers of all three implementations
on both files (`test/vectors.js`, `test/units.js`, `test/vectors.py`,
`test/units.py`, `c/vectors.c`, `c/units.c`; the C unit checker includes
`stgfull.c` to reach its internal functions). It does not need Lean. Each
implementation matches all 33 504 lines and all 1852 unit results.

Coverage, measured for JS only (V8 block counts on these vectors): the
blocks never run are fallbacks that no instance here triggers (a missing
table entry, a stored path failing its run-time check, a corner job of a
long box failing inside a narrow box, the last test of the small-case
guard `wInf`) and the lookup into `tabT`, a table of thin boxes (long side
at least 17) that the construction consults only for one-path leaves,
whose long side is at most 9. `tCan` (both ends away from the corners)
tries candidate steps in a fixed order and runs each with `Two.tRun`; its
U-turn steps come last. In whole paths no U-turn step was reached: in
900 000 random draws on 14 boxes with sides from 8 to 30 (ends anywhere,
ends at most 3 apart, or both ends within 2 cells of the same side) an
earlier step always succeeded. The U-turn step is tested by the unit lines.

Not tested: instances outside these sets (in particular boxes larger than
`60 × 137`, `20 × 300` and `40 × 95` in the comparison with Lean).

## Speed

`test/timing.c` and `test/timing.js` time random acceptable instances and
check that each output is a Hamiltonian path (they do not compare with
Lean). On one 4-core desktop machine, C: `200 × 200` mean 29 ms, worst
67 ms; `400 × 400` mean 189 ms, worst 887 ms; `64 × 1000` mean 4 ms; 5
instances each; `1000 × 1000` mean 2.5 s, worst 7.3 s, 3 instances. JS (5
other random instances each): `200 × 200` mean 79 ms, `400 × 400` mean
1.2 s, worst 5.4 s, `64 × 1000` mean 26 ms. Python was not timed. In
C the paths of candidate steps that fail are freed at once (4 MB resident at
`400 × 400`).

## Licence

CC0 1.0, like the rest of the repository.
