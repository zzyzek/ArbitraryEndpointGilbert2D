Arbitrary Endpoint 2D Gilbert Curve
---

[![17x17 st Gilbert curve](img/stgilbert-17x17-8_2-11_11.png)](https://zzyzek.github.io/ArbitraryEndpointGilbert2D/demo/)

This project provides descriptions, formal verification and reference implementations of a Gilbert-like space filling curve in 2D with arbitrary endpoints.

[Demo](https://zzyzek.github.io/ArbitraryEndpointGilbert2D/demo/)

## AI Disclosure

The majority of this project used AI to create the documentation, formal verification and reference implementations (Opus 5.5, Fable 5.2, Neon 4).


## st-Gilbert (`v5_stable`): Formally Proved Arbitrary-Endpoint Generalized Hilbert Curves

`st-Gilbert` (`stgFull`) constructs a Hamiltonian path between **any** two acceptable cells `s` and `t` on **any** `w × h` 2D integer grid. It is formally verified in Lean 4 (`lean/`) with zero `sorry`, zero `native_decide`, and standard axioms only (`propext`, `Classical.choice`, `Quot.sound`), and transcribed bit-for-bit to standalone C, JavaScript, and Python reference implementations (`ref/`).

For the full illustrated algorithmic specification (layers, invariants, cut orderings, control-path diagrams, and base tables), see [`docs/ALGORITHM.md`](docs/ALGORITHM.md) or the rendered offline HTML at [`docs/ALGORITHM.html`](docs/ALGORITHM.html) (rebuild via `./docs/build.sh`).

## Key Properties (Formally Proved in Lean 4)

Main entry theorem: `StGilbert.stgFull_main` (`lean/StGilbert/FullMain.lean`), together with `stgPath_main`, `stgAll_main`, `stgAny_main`, `stgFull_hilbert`, and `AvgRun.lean`:

| Property | Scope | Proved Bound | Measured (`v5_stable` C, sampled) |
|---|---|---|---|
| **Existence & Exactness** | Every `w × h`, distinct `s, t` | Hamiltonian path exists ⟺ `IpsAcc`; `stgFull` builds it | 0 diffs across 33,504 paths + 1,852 units |
| **Exact 2D Hilbert** | `2^k × 2^k` (`k ≥ 2`), `(0, 0) → (2^k − 1, 0)` | Identical to the classic 2D Hilbert curve (`stgFull_hilbert`) | Exact for all tested `k` |
| **Max Straight Run** | Corner jobs (`stPath`) | `≤ 12` cells (`RunLE 11`) | `4–6` cells |
| | One-interior (`onePath`) | `≤ 17` cells (`RunLE 16`) | `4–6` cells |
| | Near-square rules (`stgRules`) | `≤ 22` cells (`RunLE 21`) | `4–8` cells |
| | Long boxes (`min ≥ 20`, `stgAll`) | `≤ 24` cells (`RunLE 23`) | `5–8` cells |
| | All boxes with `min ≥ 4` (`stgFull`) | `≤ 42` cells (`RunLE 41`) | `4–9` cells |
| **Turn Density / Avg Run** | Corner jobs (`stPath_turns`) | `≥ 40%` turns (avg run `< 3.5` cells) | `75–81%` (avg `~2.25`) |
| | One-interior (`onePath_turns`) | `≥ 30%` turns (avg run `< 4.33` cells) | `75–80%` (avg `~2.27`) |
| | `stgAll` / `stgRules` / `longPath` | `≥ 25%` turns (avg run `< 5.0` cells) | `75–80%` (avg `~2.29`) |
| | Narrow tiles (`excTile_turns`) | `≥ 16.7%` turns (avg run `< 7.0` cells) | `70–84%` (avg `~2.30`) |
| **Euclidean Dilation** | Corner jobs (`stPath_dil_euclid`) | `≤ 32` (`5.33×` Hilbert's `6`) | `4.3–6.1` |
| (`max_S \|x − y\|² / \|S\|`) | One-interior (`onePath_dil`) | `≤ 44` (`7.33×` Hilbert) | `4.3–7.5` |
| | Near-square (`min ≥ 4`, aspect `≤ 9/4`, `stgPath_main`) | `≤ 56` (`9.33×` Hilbert) | `4.3–10.0` (squares), up to `14.1` |
| | All boxes & aspects (`α = max/min`, `stgFull_main`) | `≤ 94 + 197(1 + α)` (matches unavoidable `Ω(α)` lower bound) | `9.5–23.5` (`α ∈ [2.3, 10]`) |

Boxes with `min(w, h) ≤ 3` have no constant run bound (e.g., `2 × n` with both ends on one short edge forces runs of length `n`), and are handled via the constructive Itai–Papadimitriou–Szwarcfiter (IPS) solver (`ipsBox`).

## Quick Start (`ref/`)

Three standalone implementations in `ref/` reproduce the Lean `stgFull` definition identically (zero diff against Lean test vectors):

```bash
# Command line: w h sx sy tx ty  (prints "x y" per cell; empty if no Hamiltonian path exists)
make -C ref/c && ./ref/c/stgfull 32 32 0 0 31 0
node ref/js/stgfull.js 32 32 0 0 31 0
python3 ref/python/stgfull.py 32 32 0 0 31 0

# Run full cross-implementation test suite (33,504 paths + 1,852 unit tests; no Lean needed)
(cd ref && ./test/run_all.sh)

# Launch the interactive web demo (then open http://localhost:8000/demo/)
python3 -m http.server 8000
```

Library entry points (see [`ref/README.md`](ref/README.md) for full API, table export tools, and benchmarks):

- **C (`ref/c/stgfull.h`):** `int *stgilbert(int w, int h, int sx, int sy, int tx, int ty, int *len);`
- **JavaScript (`ref/js/stgfull.js`):** `stgilbert(w, h, [sx, sy], [tx, ty])`
- **Python (`ref/python/stgfull.py`):** `stgilbert(w, h, (sx, sy), (tx, ty))`

## Building & Verifying the Lean Proofs (`lean/`)

Requires Lean 4 (`lean/lean-toolchain`) and `lake`. Always cap memory when building from scratch (several kernel table checks use several GB of RAM):

```bash
cd lean
systemd-run --user --scope -q -p MemoryMax=8G -p MemorySwapMax=0 lake build StGilbert
```

All main theorems depend exclusively on `[propext, Classical.choice, Quot.sound]`, with zero `sorry` and zero `native_decide` (finite table checks use `decide +kernel`).

## Repository Layout

| Path | Contents |
|---|---|
| `demo/` | Interactive HTML5 canvas web demo (`demo/index.html`, `demo/demo.js`, `demo/style.css`) modeled after `jakubcerveny/gilbert`'s demo, with width/height/`s`/`t` inputs, random valid draws, interactive grid clicks, and SVG export |
| `docs/` | Illustrated algorithm specification (`docs/ALGORITHM.md`, `docs/ALGORITHM.html`), 19 SVG diagrams (`docs/figs/`), figure generator (`docs/gen_figures.py`), and Pandoc build script (`docs/build.sh`) |
| `lean/` | Lean 4 definitions and formal proofs (`StGilbert/FullMain.lean`, `StgMain.lean`, `Dil*.lean`, `Runs*.lean`, `AvgRun.lean`, `Hilbert.lean`, leaf tables) |
| `ref/` | Verified C, JavaScript, and Python reference implementations, exported leaf tables (`ref/data/tables.json`), and test vectors (`ref/test/`) |
| `notes/` | Project status & handoff (`notes/HANDOFF.md`), chronological Lean development log (`notes/lean-status.md`), legacy ZZN documentation (`notes/legacy-zzn.md`), and historical design notes |
| `provable/` | Exploratory JS/C prototypes, table generators, and witness checkers used while designing the Lean proof |
| `js/`, `c/`, `python/`, `tests/` | Earlier (Oct 2026) unproved ZZN-based `GilbertPath` implementation (supports colour-incompatible pairs via a single diagonal step); see [`notes/legacy-zzn.md`](notes/legacy-zzn.md) |

## Licence

CC0 1.0 Universal (public domain). See [`LICENSE`](LICENSE).
