# Legacy ZZN-based st-Gilbert (`js/`, `c/`, `python/`, Oct 2026)

> **Historical note:** This document preserves the README and test report for the earlier (2026-10-08) unproved ZZN-based `GilbertPath` implementation in `js/`, `c/`, `python/`, and `tests/`. For the current formally proved `v5_stable` construction and its verified reference implementations, see [`../README.md`](../README.md), [`../docs/ALGORITHM.md`](../docs/ALGORITHM.md), and [`../ref/README.md`](../ref/README.md).

---

## Overview

`stgilbert` builds a generalized Hilbert ("Gilbert") curve on a `w × h` rectangle from any cell `s` to any cell `t`. The path visits every cell exactly once, using orthogonal steps only. The exception is when `s` and `t` are not color compatible: then the path has exactly one diagonal step. When `s` and `t` are the two corners of one edge, the output is identical to `gilbert2d` (`https://github.com/jakubcerveny/gilbert`).

The construction is `GilbertPath` from `ArbitraryEndpointGilbert2D-Paper`. It keeps the Gilbert curve's frames, templates and cut arithmetic. It joins the pieces through junctions on the cuts (virtual endpoints). If `s` and `t` fall in the same piece, the path loops out of that piece and back. The header of `js/stgilbert.js` defines the terms and the search order.

The three versions produce identical paths. They use the two-color Zig-Zag Numberlink (ZZN) library from `r2k2zzn lib/` (1.0.0, copied into each directory), whose three versions also give identical results.

| Directory | Files | Needs |
|---|---|---|
| `js/` | `stgilbert.js` | `zzn.js` alongside |
| `c/` | `stgilbert.c`, `stgilbert.h`, `cli.c`, `Makefile` | `zzn.c`, `zzn.h` alongside |
| `python/` | `stgilbert.py` | the `zzn/` package alongside |

### Changes from `gilbert_ep`

The search order and its constants are unchanged. What changed:

- **Finished ZZN library.** The IPS test, the ZZN solver for loops, and the exact solvers all come from the finished library. The old version used the earlier `zzn_solve`.
- **Exact orthogonal fallback at any size.** Uses the library's IPS construction (`hamiltonianPath`). Previously the plug DP was limited to a short side of at most 12.
- **Exact diagonal fallback built on ZZN.** Splitting the path at its diagonal step `p→q` leaves two orthogonal paths `s→p` and `q→t`, a two-color ZZN instance. Inside the recursion it is still limited to small or narrow boxes (`DIAG_MAX_AREA`, `DIAG_NARROW`), because it may try many pairs.
- **Two-pass ZZN step.** Loops whose two-segment piece needs the ZZN solver are tried twice. The first pass skips thin pieces (a side ≤ 10) on which a ZZN catalogue entry fires. The second pass is exact.
- **Whole-rectangle fallback.** If the search of the whole rectangle fails or runs out of budget, the exact solvers run on the whole rectangle without the size limit, and the result is flagged (`fallback`).

### Use

```bash
node js/stgilbert.js 64 48 5 7 40 30          # prints the path, one "x y" per line
make -C c && c/stgilbert 64 48 5 7 40 30
python3 python/stgilbert.py 64 48 5 7 40 30

c/stgilbert < instances.txt                   # batch: one "w h sx sy tx ty" per line
python3 python/stgilbert.py < instances.txt   # same output as tests/batch.js for the JS version
```

Batch lines are `ok <cells> <diagonals> <fnv1a hash of the "x y" lines>` (plus ` fallback`), or `<status>: <reason>`.

```js
var stg = require("./js/stgilbert.js");
var res = stg.stgilbert(64, 48, 5, 7, 40, 30);
// res.status: "ok" | "infeasible" | "error"
// res.x, res.y: Int32Array coordinates of the path       (when "ok")
// res.path:     [[x,y], ...], built on first access      (when "ok")
// res.reason:   explanation                              (otherwise)
// res.stats:    { calls, zzn_calls, exact_calls, budget_hit, fallback }
```

```c
#include "stgilbert.h"
stg_result res;
if (stgilbert(64, 48, 5, 7, 40, 30, &res) == STG_OK) { /* res.path[0 .. res.n-1] */ }
stg_result_free(&res);
```

```python
from stgilbert import stgilbert
res = stgilbert(64, 48, 5, 7, 40, 30)   # {"status", "path": [(x, y), ...], "reason", "stats"}
```

Coordinates have x to the right and y up. "Counterclockwise" loops are tried first. For screen coordinates (y down), set `CCW_SIGN` (`STG_CCW_SIGN` in C) to `-1`.

### Tests

| Script | Checks |
|---|---|
| `tests/test_corner.js N` | every corner-pair frame up to `N × N` against `tests/gilbert2d.js`, a JS port of `gilbert2d.py` |
| `tests/brute_diag.c` + `tests/test_truth.js` | exhaustive search per `(s, t)` for a path with the required diagonal steps, compared with `stgilbert` |
| `tests/gen_instances.js` + `tests/batch.js` | random and thin instance sets (the `gilbert_ep` seeds); one result line per instance, with a path hash, for comparing implementations |

---

## Test Results (2026-10-08)

Node v24, one run each. "Old" is `gilbert_ep.js` from `sandbox/gilbert2d_ep` (with `~/claude/r2k2zzn/zzn_solve.js`). "New" is `stgilbert.js` with `zzn.js` 1.0.0.

### Correctness

| Check | Result |
|---|---|
| Corner endpoints vs `gilbert2d`, all frames up to `32 × 32` (`tests/test_corner.js 32`) | 5,570 identical, 0 different. In 322 frames `gilbert2d`'s own output is not a valid `s–t` path; `stgilbert` returns a valid path in all 322. |
| Brute force, every `(s, t)` on every grid of area ≤ 36 (`brute_diag.c`, `test_truth.js`) | 72,440 pairs: 38,112 solved, 34,328 infeasible (all agree), 0 misses, 0 whole-rectangle fallbacks |
| Random set, 3,000 instances, `w, h ≤ 80` (`gen_instances.js rand 3000 80`) | 2,715 ok, 285 infeasible, 0 errors, 0 fallbacks |
| Thin set, 3,000 strips (`gen_instances.js thin 3000`) | no errors, 0 fallbacks |

### Straight runs (instances at least 4 across)

| Set | Runs > 6, new | Runs > 6, old | Runs > 10, new | Runs > 10, old | Worst (both) |
|---|---|---|---|---|---|
| random (2,591) | 8 | 9 | 6 | 5 | 30, `17 × 62` from `(0,33)` to `(2,33)` |
| thin (2,386) | 19 | 21 | 16 | 16 | 129, `10 × 159` from `(2,129)` to `(3,129)` |

### Identical output across JS, C, and Python

Batch lines (status, length, diagonal count, FNV-1a hash of the path) are byte-identical across JS, C, and Python on:
- 3,000 random (`w, h ≤ 80`),
- 3,000 thin,
- 7,812 corner-pair frames up to `32 × 32`,
- 72,440 brute-force pairs (area ≤ 36),
- `256 × 256` and two `1024 × 1024` instances.

C is clean under `-Wall -Wextra`, AddressSanitizer, and UndefinedBehaviorSanitizer on 600 instances.

### Time

| Case | JS | C | Python |
|---|---|---|---|
| random set, 3,000 | 22.8 s | 4.4 s | 304 s |
| thin set, 3,000 | 20.8 s | 3.4 s | 258 s |
| `1024 × 1024`, corner endpoints | 2.5 s | 0.45 s, 11 MB | 37 s, 216 MB |
| `1024 × 1024`, `(100,200)` to `(900,700)` | 2.5 s | 0.47 s | 39 s |
| `4096 × 4096`, `(1000,2000)` to `(3000,77)` | 38 s, 956 MB | 7.7 s, 150 MB | |
