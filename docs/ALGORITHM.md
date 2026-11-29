---
title: "The st-Gilbert (v5_stable) Algorithm"
subtitle: "Constructing Hilbert-like space-filling curves between arbitrary endpoints on any 2D integer grid"
---

The **st-Gilbert (`v5_stable`)** algorithm constructs a Hamiltonian path between any acceptable pair of endpoints on any 2D integer grid, with formally proved bounds on straight runs, turn density, and Euclidean dilation. Each section gives a conceptual overview illustrated by figures, followed by an **Implementation Details** box containing exact thresholds, cut formulas, and identifiers from the Lean 4 specification (`lean/StGilbert/`) and reference implementations (`ref/`).

All figures showing real curves are generated from `ref/c/stgfull` by [`gen_figures.py`](gen_figures.py) with exact sub-box boundaries and junction crossings overlaid.

---

## 1. Overview & Architecture

### Goal and Space-Filling Properties

The goal is to construct an arbitrary-endpoint analogue of the 2D Hilbert curve: a **Hamiltonian path** on any $w \times h$ integer grid from start cell $s$ to end cell $t$ (visiting every cell once via unit horizontal and vertical steps) that also functions as a **discrete space-filling curve** with four properties (defined formally with proved bounds in [Section 9](#proved-guarantees-implementation-checklist)):

1. **Spatial locality (bounded dilation):** Cells that are close along the 1D curve remain close in 2D Euclidean distance; every contiguous segment of length $L$ stays within a diameter of $O(\sqrt{L})$ on bounded-aspect rectangles.
2. **Short straight runs and high turn density:** The curve turns frequently (75%–80% of moves on typical grids, near the 2D Hilbert curve's 75%), keeping both maximum and average straight-run lengths small.
3. **Exact 2D Hilbert identity:** On every power-of-two square $2^k \times 2^k$ ($k \ge 2$) with endpoints $(0, 0)$ and $(2^k - 1, 0)$, the output is identical to the classic 2D Hilbert curve.
4. **Localized endpoint disruption and stability:** Routing around interior endpoints stays confined to a small sub-region around $s$ and $t$, leaving the bulk of the grid Hilbert-like and keeping most edges unchanged under small shifts of size or endpoints.

![Comparison on 16x16 between a column-by-column Hamiltonian snake (grid-length runs, poor 2D locality) and st-Gilbert v5_stable (Hilbert-like space-filling curve with maxRun = 4, 80% turns, and D2 = 4.32).](figs/fig_sfc_vs_snake.svg)

![Stability and defect localization: moving endpoint t inward from an exact 16x16 Hilbert curve confines changes to the sub-quadrant containing t, preserving 90%–99.6% of bulk edges.](figs/fig11_stability_endpoints.svg)

### Existence Criterion

Colour the grid like a checkerboard: cell $(x, y)$ is **dark** when $x + y$ is even and **light** when $x + y$ is odd. Because every unit step alternates colours, a Hamiltonian path from $s$ to $t$ requires **colour compatibility**:

- **Odd total area ($w \cdot h$ odd):** dark cells outnumber light cells by one, so both $s$ and $t$ must be dark (the colour of $(0, 0)$).
- **Even total area ($w \cdot h$ even):** dark and light cells are equal, so $s$ and $t$ must have opposite colours.

For all grids with $w \ge 4$ and $h \ge 4$, colour compatibility is both necessary and sufficient. For grids with $\min(w, h) \le 3$, Itai, Papadimitriou, and Szwarcfiter (1982; **IPS**) showed that a finite family of thin-strip separation obstructions must also be excluded.

![Checkerboard colour compatibility on odd and even grids, alongside a thin-strip IPS obstruction on 2x6.](figs/fig01_checkerboard_parity.svg)

### The Four Building-Block Job Types

The algorithm recursively partitions a rectangle into well-shaped sub-rectangles so that almost the entire grid becomes simple corner-to-corner Hilbert-like blocks. Every recursive call in the core solver is one of four job types:

![The four building-block job types: recursive cuts reduce every sub-problem down toward Corner jobs.](figs/fig00_four_job_types.svg)

1. **Corner job** *(blue)* — both endpoints lie within Manhattan distance 1 of two distinct corners. This is the Hilbert workhorse that fills the bulk of the grid.
2. **One-interior job** *(green)* — one endpoint lies within distance 1 of a corner; the other lies anywhere inside.
3. **Two-interior job** *(indigo)* — both endpoints lie anywhere inside.
4. **Two-path job** *(amber)* — an even-area box covered by two disjoint paths connecting the two endpoints to two border **ports** near opposite corners.

### Ports and Free Pairing

When both endpoints $s$ and $t$ sit close together in one corner of a box, isolating them inside a corner quadrant $Q$ allows the outer L-shaped 3/4 of the box to be filled by two Corner jobs ($R_1$ and $R_2$). The complete path starts at $s$ inside $Q$, exits $Q$ through a border cell (**port A** or **port B**), traverses the outer bridge $R_1 + R_2$, re-enters $Q$ through the other port, and finishes at $t$.

Because the outer bridge $R_1 \to R_2$ is an undirected Hamiltonian path between the cells adjacent to port A and port B, it can be traversed in either direction. The two-path solver is therefore free to choose whichever endpoint-to-port pairing succeeds and return a boolean **pairing flag**:

- **`flag = false`** ($s \to \text{port A}$ and $\text{port B} \to t$): the caller glues the outer bridge **forward**, yielding $P_1 + R_1 + R_2 + P_2$.
- **`flag = true`** ($s \to \text{port B}$ and $\text{port A} \to t$): the caller glues the outer bridge **in reverse**, yielding $P_1 + \mathrm{rev}(R_2) + \mathrm{rev}(R_1) + P_2$.

![Ports are the two doorway cells linking a zoomed quadrant Q to the outer corner bridge R1 + R2. The returned pairing flag selects whether the outer bridge is glued forward (flag = false) or reversed (flag = true).](figs/fig_ports_and_pairing.svg)

Allowing free pairing eliminates the crossing obstructions of general $k = 2$ Zig-Zag Numberlink, leaving a small closed set of geometric rules proved complete in Lean.

### The Three Universal Moves

Every decomposition in the core layers is one of three geometric moves:

![The three universal moves: Separate cuts between s and t; Zoom fences close ends into a 2-path quadrant; Peel slices an empty side off a 2-path box to shrink it toward Separate.](figs/fig_moves.svg)

1. **Separate (`sep`):** Cut straight across the box with $s$ and $t$ on opposite sides.
   - In a **1-path** job, the path crosses the cut once at a corner junction, producing two simpler 1-path jobs.
   - In a **2-path** job, zero edges cross the cut: each half already holds one endpoint and one port, so the 2-path recursion terminates directly into two independent 1-path jobs and fixes the pairing flag.
2. **Zoom (`zoom`):** Fence clustered endpoints inside an even-area corner quadrant as a **2-path job**, covering the remaining 3/4 of the box with two Corner jobs.
3. **Peel (`peel`):** Inside a 2-path job where both endpoints lie on the same side of a cut, slice off the empty even-area side (holding one port) as a Corner job, shift that port inward onto the cut line with the same checkerboard colour, and recurse on the smaller 2-path box until `sep` separates the endpoints.

---

## 2. Top-Level Dispatch, Shared Conventions & Parity

### Section Overview

This section defines the top-level dispatch of `stgFull(B, s, t)` across four grid-shape regimes, the three geometric conventions shared by all core layers, and how odd-area boxes and corner proximity are handled uniformly across the recursion.

### Four Shape Regimes

The entry point `stgFull(B, s, t)` partitions all grid shapes by short side $u = \min(w, h)$ and aspect ratio $\alpha = \max(w, h) / \min(w, h)$:

![Top-level dispatch regimes of stgFull in (short side, aspect ratio) space, with proved run and dilation bounds per regime.](figs/fig02_dispatch_map.svg)

1. **Thin strips ($u \le 3$):** Solved by the constructive IPS solver (`ipsBox`, Section 8). Thin strips can force straight runs equal to the strip length, so constant run bounds apply only for $u \ge 4$.
2. **Near-square ($u \ge 4$, $\alpha \le 9/4$):** Solved by the core recursive rules (Sections 3–5). For $u \ge 20$, these rules are proved complete with zero fallback; for $4 \le u \le 19$, any state where the two-interior rules return empty falls back to `ipsBox`.
3. **Long and thick ($u \ge 20$, $\alpha > 9/4$):** Solved by `longPath` (Section 6), which decomposes the elongated box into near-square pieces of aspect $\le 3$ handled by the core rules.
4. **Long and narrow ($4 \le u \le 19$, $\alpha > 9/4$):** Solved by `narrowPath` (Section 7), which solves a core block around $s$ and $t$ and splices tiled Hilbert-like excursions onto the empty ends.

```text
stgFull(B, s, t)
 ├── min(w, h) <= 3  ─────────────────────────────► ipsBox(B, s, t)       [Section 8]
 └── min(w, h) >= 4
      ├── aspect <= 9/4 (4w <= 9h and 4h <= 9w) ──► stgPath(B, s, t)
      │    ├── Both ends near corners ────────────► Corner job            [Section 3]
      │    ├── One end near a corner ─────────────► One-interior job      [Section 4]
      │    ├── Both ends interior ────────────────► Two-interior job      [Section 5]
      │    └── Fallback (only possible if min<20) ► ipsBox(B, s, t)       [Section 8]
      ├── aspect > 9/4 and min(w, h) >= 20 ───────► longPath(B, s, t)     [Section 6]
      └── aspect > 9/4 and 4 <= min(w, h) <= 19 ──► narrowPath(B, s, t)   [Section 7]
```

### Three Shared Conventions

![The three shared conventions: (1) well-shaped sub-boxes (sides >= 4, aspect <= 3); (2) 2-cell corner junctions matching checkerboard parity; (3) centered middle-out cuts in [L/3, 2L/3].](figs/fig_conventions.svg)

1. **Well-shaped sub-boxes (`ShapeOK`):** Every recursive piece in Sections 3–5 satisfies $\min(w, h) \ge 4$ and $\max(w, h) \le 3\min(w, h)$. Keeping all pieces well-shaped bounds both straight runs and Euclidean dilation.
2. **Parity-matching junctions (`pickC` / `flipK`):** Every cut crossing near a corner selects between the corner cell itself and its adjacent border neighbour along the cut (distance $\le 1$ from the corner). Because these two adjacent cells have opposite checkerboard colours, one always matches the colour required by the sub-box.
3. **Centered middle-out cuts (`midOut`) and canonical frames (`ffr`/`fto`):** Cut candidates are ordered outward from the midpoint ($\lfloor L/2 \rfloor, \lfloor L/2 \rfloor+1, \lfloor L/2 \rfloor-1, \dots$) inside the middle third $[L/3, 2L/3]$. Rules are defined once in a canonical origin box $[0, U) \times [0, V)$ by transforming the box in (`ffr`) and mapping the resulting path back out (`fto`).

### Parity of Cut Sub-Boxes and Endpoint Classification

- **Odd-area and even-area boxes:** Every acceptable input grid — odd or even — is solved directly. Two-path boxes (Z and W) and peeled outer slices always have **even area** because the algorithm chooses an even cut coordinate $c$ or $r$ when creating them. On an odd-area parent box ($U$ and $V$ both odd), cutting an even quadrant leaves the oddness in one outer 1-path Corner box, where odd area is handled directly by choosing an even cut along the opposite axis. Requiring even area on two-path boxes and peeled slices guarantees that every peeled Corner box works for both port colours, enabling colour-blind peeling (Section 4).
- **Corner proximity as recursion progress:** Endpoint proximity to corners (Manhattan distance $\le 1$) classifies every near-square job into one of three tiers: 2 corner ends (Corner job), 1 corner end (One-interior job), or 0 corner ends (Two-interior job). Every cut places its new crossing junction within distance 1 of a corner of each child box, strictly reducing the count of interior endpoints ($2 \to 1 \to 0$).

---

## 3. Corner Jobs (`stPath`)

### Section Overview

Corner jobs cover any well-shaped box (`ShapeOK`) with endpoints $a, b$ within distance 1 of two distinct corners. After normalizing orientation ($h \le w$, $a$ on the left edge, and $a$ at bottom-left if both ends are on the left), boxes with $w \le 11$ return a stored Hilbert-like leaf path from `tab1`. Larger boxes ($w \ge 12$) apply one of three cuts into smaller well-shaped Corner jobs, rounding the cut to an even integer whenever the perpendicular side is odd so every child remains colour-compatible.

### The Three Control Paths

![Layer 1 (stPath) corner job decomposition rules on real v5_stable curves: Rule 3 (bottom and transposed left), Rule 1 (vertical bisection), and Rule 2b (elongated strip U-turn).](figs/fig03_corner_rules.svg)

1. **Near-square U-turn (Rule 3, panels a & b):** Applies when both ends lie on the same edge (bottom, top, or left) and $2w \le 3h$. Splits into three Corner boxes forming a Hilbert U-turn: two lower boxes $B_1, B_3$ flanking a full-span opposite half $B_2$. Ends on the left edge apply this rule in the transposed frame; ends on the top edge mirror vertically first.
2. **Vertical bisection (Rule 1, panel c):** Applies when the ends lie on opposite sides (left and right) and Rule 3 is inactive (either $2w > 3h$ or the ends sit at diagonally opposite corners). Splits vertically near $w/2$ and crosses once near the bottom of the cut.
3. **Elongated strip U-turn (Rule 2b, panel d):** Applies when both ends lie on the same short side (left edge) and $2w > 3h$. Slices off an even-width left strip carrying two paths ($a$ exiting at bottom-right, $b$ entering at top-right), joined across two junctions to one Corner job on the right remainder. Strips with both sides $\le 11$ use stored two-path table `tab2`; larger strips split horizontally at $\lfloor h/2 \rfloor$ into two Corner jobs.

### Exact 2D Hilbert Recursion

On every $2^k \times 2^k$ square ($k \ge 4$) with endpoints $(0, 0)$ and $(2^k - 1, 0)$, Rule 3 cuts at $r = 2^{k-1}$ and $w/2 = 2^{k-1}$, producing two lower $2^{k-1} \times 2^{k-1}$ quadrants $Q_0, Q_3$ and one top rectangle $B_2$ of size $2^k \times 2^{k-1}$. Because $B_2$ has aspect ratio $2 > 3/2$ with endpoints at its bottom corners, the next recursive call immediately applies **Rule 1** to bisect $B_2$ vertically into the two upper quadrants $Q_1, Q_2$. Together with exact Hilbert $4 \times 4$ and $8 \times 8$ leaves in `tab1`, this produces the exact 2D Hilbert curve for all $k \ge 2$.

![Three-step diagram showing how 3-box Rule 3 followed by 2-box Rule 1 on the top half reproduces the exact 4-quadrant 2D Hilbert curve.](figs/fig04_hilbert_recursion.svg)

> **Implementation Details (Section 3 — `Corner.lean`):**
> - **Invariant `Inv1(B, a, b)`:** `ShapeOK(B)`, `Compat(B, a, b)`, $a, b$ within Manhattan distance $\le 1$ of two distinct corners (`NearC`).
> - **Normalization:** Transpose if $w < h$; lookup `tab1` if $w \le 11$; mirror left-right (`refl`) if both ends have $x > x_0 + 1$; swap $(a, b)$ and reverse output if `¬First(B, a, b)`.
> - **Cut formulas:**
>   - Rule 1: `cut1(w, h)` $= \lfloor w/2 \rfloor$, minus $1$ if $h$ odd and $\lfloor w/2 \rfloor$ odd.
>   - Rule 3: `r3h(h)` $= \text{largest even} \le \lfloor h/2 \rfloor$; bottom widths $\lfloor w/2 \rfloor$ and $w - \lfloor w/2 \rfloor$.
>   - Rule 2b: `cs2b(w, h)` $= \text{largest even} \le \min(\lfloor w/2 \rfloor, 3\lfloor h/2 \rfloor)$. *(A legacy `Ok2a`/`case2a` branch remains in code for proof continuity, though $2w > 3h$ implies $w > 3\lfloor h/2 \rfloor$, so transposed `case3` handles every `Ok2a`-eligible box first.)*
> - **Junction parity:** Each crossing cell is offset by `flipK(q, p) ∈ {0, 1}` along the cut so the first child's endpoint has colour opposite to $a$ (or $b$).

---

## 4. One Interior Endpoint (`onePath`: S and Z Jobs)

### Section Overview

One-interior jobs cover a well-shaped box where endpoint $\pi$ lies within distance 1 of a corner and endpoint $x$ lies anywhere inside. When $x$ also lies within distance 1 of another corner, the box delegates immediately to a Corner job (Section 3). Otherwise, the box is framed with $\pi$ near $(0, 0)$ in $[0, U) \times [0, V)$ and solved by mutual recursion between one-path **S jobs** and two-path **Z jobs**. S jobs prioritize 1-path reductions (**L-split** on near-squares, **Separate** on elongated boxes) and fall back to **Zoom** into an even-area Z quadrant when $x$ lies near $\pi$'s corner; Z jobs repeatedly **Peel** empty even sides as Corner jobs until a straight cut separates $\pi$ from $x$.

### Part A: One-Path S Jobs ($\pi \to x$)

Small boxes ($\max \le 7$, or $\max \le 9$ and $\min \le 7$) return a stored path from `tabG`. Larger boxes try four moves in both the base frame and its transpose, taking the first valid middle-third cut:

![Layer 2 (onePath) S-job control paths: lsplit (near-square priority), sep (elongated), zoom into Z, and thin-box uturn.](figs/fig05_one_s_rules.svg)

1. **L-split (`lsplit`, panel a — first on near-squares $2\max \le 3\min$):** Partitions into three well-shaped pieces: two Corner jobs ($C_1$ bottom-left, $C_2$ full-height right) plus a smaller one-interior job in the top-left containing $x$, preserving a Hilbert U-turn across 3/4 of the box.
2. **Separate (`sep`, panel b — first on elongated boxes $2\max > 3\min$):** Cuts vertically between $\pi$ and $x$ into a Corner job (holding $\pi$) and a smaller one-interior job (holding $x$), crossing once near either end of the cut.
3. **Zoom into Z (`zoom`, panel c):** When $x$ lies in the bottom-left quadrant $[0, c) \times [0, r)$ (off its 4 inner port cells), selects an even-area quadrant $Q$ for a two-path **Z job** and covers the outer right and top-left boxes with Corner jobs $P_R, P_T$. When $U \cdot V$ is even, both $P_R$ and $P_T$ are even; when $U \cdot V$ is odd, one outer Corner box absorbs the oddness.
4. **Thin-box U-turn (`uturn`, panel d):** Slices off an even leaf strip holding $\pi$ and $x$ (solved by stored 2-path table `tabZs`) and attaches a Corner job on the right.

A final fallback widens `sep` to the middle half of the side if all middle-third cuts are blocked.

### Part B: Two-Path Z Jobs (Inside an S Zoom)

An `S zoom` passes its even-area quadrant $Q$ (transposed if needed so $U \ge V$) to a **Z job** with $\pi$ near $(0, 0)$, $x$ inside, and two border ports: **$E_1$** (right edge near bottom-right) and **$E_2$** (top edge near top-left). As shown in [Ports and Free Pairing](#ports-and-free-pairing), Z returns two disjoint paths $(P_1, P_2)$ and a pairing flag:
- `flag = false` (**H pairing**): $\pi \to E_1$ and $E_2 \to x$ (outer bridge $P_R + P_T$ glued **forward**).
- `flag = true` (**V pairing**): $\pi \to E_2$ and $E_1 \to x$ (outer bridge glued **in reverse**).

Small boxes (`zLeaf`) look up `tabZo`. Larger boxes take the first valid middle-third cut from five rules:

![Layer 2 Z two-path decomposition rules: hsplit, vsplit, zoom, vpeel, and hpeel on canonical U x V boxes.](figs/fig06_one_z_rules.svg)

- **Terminating separations (zero crossings on the cut):**
  1. **Horizontal separate (`hsplit`):** Cuts horizontally below $x$ (bottom even). Bottom becomes a Corner job ($\pi \to E_1$); top becomes a one-interior job ($E_2 \to x$). Returns `flag = false`.
  2. **Vertical separate (`vsplit`):** Cuts vertically left of $x$ (left even). Left becomes a Corner job ($\pi \to E_2$); right becomes a one-interior job ($E_1 \to x$). Returns `flag = true`.
- **Shrinking peels (empty even sides solved as Corner jobs):**
  3. **Double peel (`Z zoom`):** Peels both the right box $P_R$ and top-left box $P_T$ as Corner jobs simultaneously, recursing Z on the smaller quadrant.
  4. **Right peel (`vpeel`):** Peels the empty even right side as Corner job $P_R$, shifts port $E_1$ left onto the cut line with the same colour, and recurses Z on the left box.
  5. **Top peel (`hpeel`):** Peels the empty even top side as Corner job $P_T$, shifts port $E_2$ down onto the cut line with the same colour, and recurses Z on the bottom box.

Horizontal cuts (`hsplit`, `zoom`, `hpeel`) are skipped when the box is already wide ($3V < 2U$ or $V < 8$).

### Colour-Bit Look-Ahead Without Backtracking

At the top of `S zoom` (and `T zoom` in Section 5), trying colour bit $a = 0$ and then $a = 1$ suffices to solve the entire two-path recursion with zero internal backtracking:

![Colour-bit propagation pipeline: bit a fixes ports (cA, cB) at the top zoom; every peel is colour-blind and preserves (cA, cB) identically down to the terminal sep or leaf, where at least one of a in {0, 1} matches.](figs/fig13_colour_bit_pipeline.svg)

1. **Bit $a$ fixes both ports:** Selecting bit $a \in \{0, 1\}$ picks the first port cell on $Q$, determining $R_1$'s adjacent entry cell; $R_1$'s area parity determines its exit cell, fixing $R_2$'s entry, exit, and thus the second port cell on $Q$.
2. **Peels are colour-blind and colour-preserving:** Cut selection inside Z (and W) depends solely on box geometry and endpoint positions. Each peel slices off an empty **even-area** side $R$ holding port $p$ and selects the new inner port $n_p$ with $\operatorname{col}(n_p) = \operatorname{col}(p)$. Its adjacent partner $j_c$ inside $R$ has opposite colour $1 - \operatorname{col}(p)$, so `stPath` succeeds on the even box $R$ for both colour bits and the shrunk child receives the exact same port colours.
3. **Terminal compatibility:** Both colour bits follow the identical peel tree to the same terminal `sep` or leaf. A terminal `sep` is compatible with at least one bit $a \in \{0, 1\}$ (both bits when the outer box was odd, one when even), and every leaf table entry is kernel-verified to succeed for at least one bit.

> **Implementation Details (Section 4 — `One.lean`, `OneLA.lean`):**
> - **Base predicates:** `sLeaf(U, V)` $\equiv \max \le 7 \lor (\max \le 9 \land \min \le 7)$; `zLeaf(U, V)` $\equiv \max \le 7 \lor (\min \le 7 \land \max \le 8)$; `zWide(U, V)` $\equiv 3V < 2U \lor V < 8$.
> - **S candidate order (`sCandsOrd`):**
>   - Near-square ($2\max \le 3\min$): `lsplit` (`midREvenOrd` on $c$, `midROrd` on $r$) → `sep` (`midROrd`) → `zoom` (`midROrd`) → `uturn` → fallback `sep` (`halfROrd`).
>   - Elongated ($2\max > 3\min$): `sep` (`midROrd`, long side first) → `zoom` → `lsplit` → `uturn` → fallback `sep` (`halfROrd`).
> - **Z candidate order (`zCandsOrd`):** `hsplit` → `vsplit` → `zoom` → `vpeel` → `hpeel`, all cuts in `midROrd`.

---

## 5. Two Interior Endpoints (`tCan` and Two-Path W Jobs)

### Section Overview

Two-interior jobs cover near-square boxes ($\alpha \le 9/4$) where both $s$ and $t$ lie strictly away from all corners. Top-level **T jobs** (`tCan`) try a centered separating cut (**T sep**) into two one-interior jobs; when $s$ and $t$ sit close together, they **Zoom** (`tZoom`) into an even corner quadrant as a **two-path W job** (`wGo`) so the outer 3/4 of the box remains pure Corner bulk. Because both endpoints are free inside W, peeling can occur from any of the four sides across two closed port layouts (**O** and **P**) until a straight cut separates $s$ from $t$.

### Part A: Top-Level T Jobs (`tCan`)

`tCan` translates the box to $[0, U) \times [0, V)$ and executes the first succeeding candidate from a 6-pass priority list built from three moves:

![Layer 3 (tCan) T-job control paths: centered tSep, centered tZoom isolating close endpoints into a single W quadrant, and tUturn.](figs/fig08_two_t_rules.svg)

1. **Separate (`tSep`, panel a):** Cuts vertically or horizontally between $s$ and $t$, crossing once near a border edge into two one-interior jobs (`onePath`). Junction candidates try the **far edge** opposite the average transverse position of $s$ and $t$ first, forming a Hilbert U-arch.
2. **Quadrant Zoom (`tZoom`, panel b):** Fences $s$ and $t$ inside an even corner quadrant $[0, c) \times [0, r)$ (spawning a two-path **W job**), covers the outer L-shape with two Corner jobs $R_1, R_2$, tries both colour bits $a \in \{\text{false}, \text{true}\}$, and glues $R_1 \to R_2$ forward or reversed according to W's returned pairing flag (as in [Ports and Free Pairing](#ports-and-free-pairing)).
3. **U-turn (`tUturn`, panel c):** Slices off an empty side strip as a Corner job $R_s$ and splits the remaining box perpendicular to the strip into two one-interior jobs $B_0, B_1$.

**Candidate ordering (axis stability and defect localization):**
- **Axis priority:** Cut the longer side first once aspect exceeds $4/3$ ($3U > 4V$ or $3V > 4U$); within $4/3$, cut the axis with larger endpoint separation ($|s_y - t_y|$ vs. $|s_x - t_x|$).
- **Six passes (cuts ordered `midOut`):** Pass 1 tries centered well-shaped `tSep` ($c \in [3L/8, 5L/8]$). Pass 2 tries centered well-shaped `tZoom` (`midROrd`), isolating close endpoints into 1/4 of the box while preserving 3/4 Hilbert bulk (panel b). Passes 3–6 try off-center well-shaped `tSep`, off-center `tZoom`, thin `tSep`, and `tUturn`.

For every box with $U, V \ge 20$ and aspect $\le 9/4$, `tCan` is proved complete (zero IPS fallback).

### Part B: Two-Path W Jobs (Inside a T Zoom or Long-Box Ring)

A **W job** (`wGo`) covers an even-area well-shaped box $U \times V$ with two disjoint paths connecting interior ends $s, t$ to two corner ports $p_a$ (near bottom-right) and $p_b$ (near top-left), returning $(P_1, P_2, f)$ with free pairing flag $f$.

Because both $s$ and $t$ are free, W peels from any of the four sides. Peeling the left edge moves $p_b$ onto the left vertical edge, forming a parallel-port configuration. Two canonical port layouts close cleanly under all four peel directions:

![Canonical W job layouts O and P, trapped-corner obstruction (wTrap), and the sep and peel reduction steps.](figs/fig07_two_w_rules.svg)

- **Layout O (`lp = false`):** $p_a$ on right edge near bottom-right; $p_b$ on **top** edge near top-left.
- **Layout P (`lp = true`):** $p_a$ on right edge near bottom-right; $p_b$ on **left** edge near top-left.
- **Geometric invariant (`InvW`):** Even area, `ShapeOK`, $s$ and $t$ distinct and off all 4 port cells, no **trapped corner** adjacent to both $s$ and $t$ (`¬ wTrap`, panel a — a corner pinched by both ends is unreachable from both ports), and not one of the 10 infeasible $4 \times 4$ Layout-O states (`¬ wInf`).

**Reduction rules (using `sep` and `peel` only):**

1. **Small boxes ($\min \le 9, \max \le 27$):** Lookup in `tabW`, verified against the supplied ports via `coverB`.
2. **Separate (`sepx` / `sepy`, panel b):** Middle-third cut separating $s$ and $t$ into two `ShapeOK` halves (each half even, or odd with its contained end matching that half's corner colour). With zero crossings on the cut, each half already holds one endpoint and one port, so two `onePath` calls finish W and set the pairing flag $f$.
3. **Peel (`peelx` / `peely`, panels c & d):** Slices off an empty even `ShapeOK` side as a Corner job (`stPath`), shifts its port onto the cut line with the same colour (as in [Colour-Bit Look-Ahead](#colour-bit-look-ahead-without-backtracking)), and recurses into W on the ends' half:

![All four W-peel directions showing exact new port np (colour preserved), junction jc (opposite colour), corner path PR, and resulting O <-> P layout transition.](figs/fig12_w_peel_transitions.svg)

### Completeness of `sep` and `peel` on W

On every `InvW` box with $U, V \ge 10$, call a middle-third cut leaving two even `ShapeOK` halves a **good cut**. If any good cut separates $s$ and $t$, `sep` is immediately valid. Otherwise, among the four extreme good cuts (leftmost, rightmost, bottommost, topmost), a peel fails only if an endpoint sits immediately next to that cut on a border edge (blocking a new port cell or forming a trapped corner). Two endpoints cannot simultaneously block extreme $x$-peels and extreme $y$-peels without violating `InvW` or allowing an extreme cut to separate them. Because every peel is colour-blind and preserves port colours bijectively, trying both colour bits at `tZoom` is guaranteed to succeed. Boxes with $\min \le 9$ are finite and exhaustively kernel-verified in Lean (`TwoFinAll.lean`).

> **Implementation Details (Section 5 — `Two.lean`, `TwoT.lean`):**
> - **4-way W peel transitions** ($n_p$ keeps $\operatorname{col}(p_{\text{out}})$ via `pickC`; $j_c$ has colour $1 - \operatorname{col}(p_{\text{out}})$; `cGo` solves the peeled even box):
>
> | Peel direction | Peeled corner box $R$ | New port $n_p$ & junction $j_c$ | Child frame & layout | Gluing ($z'$ mapped back) |
> |---|---|---|---|---|
> | `peelx(c)`, ends **right** ($c \le s_x, t_x$) | Left $[0, c) \times [0, V)$ ($p_b \to j_c$) | $n_p \in \{(c, V-1), (c, V-2)\}$, $j_c = (c-1, n_{p,y})$ | Shift $x \mapsto x - c$; **Layout P** (`true`) | $f'$: $(P_1 + \mathrm{rev}(P_R), P_2, \text{true})$ else $(P_1, P_R + P_2, \text{false})$ |
> | `peelx(c)`, ends **left** ($s_x, t_x < c$) | Right $[c, U) \times [0, V)$ ($p_a \to j_c$) | $n_p \in \{(c-1, 0), (c-1, 1)\}$, $j_c = (c, n_{p,y})$ | Identity; **keeps `lp`** | $f$: $(P_1, P_R + P_2, \text{true})$ else $(P_1 + \mathrm{rev}(P_R), P_2, \text{false})$ |
> | `peely(r)`, ends **top** ($r \le s_y, t_y$) | Bottom $[0, U) \times [0, r)$ ($p_a \to j_c$) | $n_p \in \{(U-1, r), (U-2, r)\}$, $j_c = (n_{p,x}, r-1)$ | Frame $k=(\mathrm{lp},\mathrm{lp}), \mathrm{sw}=\neg\mathrm{lp}$; **flips `!lp`**, ports $(\mathrm{ffr}(p_b), \mathrm{ffr}(n_p))$ | Flag inverts: $f'$: $(P_1 + \mathrm{rev}(P_R), P_2, \text{false})$ else $(P_1, P_R + P_2, \text{true})$ |
> | `peely(r)`, ends **bottom** ($s_y, t_y < r$) | Top $[0, U) \times [r, V)$ ($p_b \to j_c$) | $n_p \in \{(0, r-1), (1, r-1)\}$, $j_c = (n_{p,x}, r)$ | Identity; **Layout O** (`false`) | $f$: $(P_1 + \mathrm{rev}(P_R), P_2, \text{true})$ else $(P_1, P_R + P_2, \text{false})$ |
>
> - **W axis order (`wYFirst`):** Try Y before X iff $3V > 4U$, or ($3U \le 4V \land |s_y - t_y| > |s_x - t_x|$).
> - **T split orientation (`spOrder`):** `false` (right full-height $R_1$) first if $V \le U$, else `true` (top full-width $R_1$) first.
> - **Infeasible `4 × 4` O states (`wInf`):** `lp = false`, $U = V = 4$, both $s, t \in \{(1,0), (0,1), (2,1), (1,2)\}$.

---

## 6. Long Thick Boxes (`longPath`, $\min \ge 20$, aspect $> 9/4$)

### Section Overview

`longPath` handles elongated boxes ($\alpha > 9/4$) with short side $u \ge 20$. The box is oriented with its **long side vertical** ($U \le V$) and decomposed into pieces of aspect $\le 3$ joined end-to-end, keeping every slice at least $\mathrm{abL}(U) = \max(8, \lceil U/3 \rceil)$ rows thick so dilation stays bounded by $O(\alpha)$.

### Two Long-Box Helpers

1. **Long Corner Jobs (`lcGo`):** Extends Corner jobs to arbitrary aspect ratio. Once aspect $\le 3$, it delegates to `stPath`. Otherwise:
   - Ends on **opposite short sides**: halves horizontally near $V/2$ (made even if $U$ odd).
   - Ends on the **same short side**: splits vertically into two parallel lanes at $U/2$ (made even if $V$ odd), joined at the far end (panel b of the both-interior diagram below).
2. **Rings (`ringO` and `ringP`):** Wraps a near-square even two-path W box $M$ around endpoint(s) using `lcGo` lanes around the outside — `ringO` when $M$ sits at one end of the box (strip $S$ + top cap $A$), and `ringP` when $M$ sits in the middle (bottom cap $D$ + full-height strip $S$ + top cap $A$; panels d & e below).

### Long One-Interior (`lsGo`) and Both-Interior (`ltCan`) Control Paths

When either endpoint lies near a corner, `longPath` invokes `lsGo`; otherwise it invokes `ltCan`.

**Long one-interior (`lsGo`, $p$ near bottom-left):** Delegates to `onePath` if aspect $\le 3$, or `lcGo` if $x$ is also near a corner. Otherwise tries four patterns in order:

![Layer 4 (lsGo) long one-interior control paths: top cap, bottom ringO, mid ringO over lcGo, and single-level column split.](figs/fig14_long_one_interior.svg)

- **Top cap (Step 2):** Places a near-square `onePath` cap ($\le 3U$ tall) containing $x$ above a `lcGo` base.
- **Bottom `ringO` (Step 3):** Wraps both $p$ and $x$ inside a bottom `ringO` box $M$.
- **Mid `ringO` over `lcGo` (Step 4):** Mirrors horizontally so $x$ is on the left, places `lcGo` below $x$, and wraps $x$ inside a `ringO` box above it.
- **Single-level column split (Step 5):** Runs `lcGo` up the left column and `lsGo1` (identical to `lsGo` without Step 5, so column width halves at most once) down the right column.

**Long both-interior (`ltCan`, both ends interior):** Tries three patterns in order:

![Layer 4 (longPath) control paths: real ltSplit and same-edge lcGo curves, plus schematics for 3-column bandCan, ringO, and ringP.](figs/fig09_long_rules.svg)

1. **Horizontal split (`ltSplit`, panel a):** Cuts horizontally between $s$ and $t$ near $V/2$ (both halves $\ge \mathrm{abL}(U)$ rows tall) and solves both halves via `lsGo`.
2. **Horizontal band (`bandCan`, panel c):** Encloses horizontally separated ends at similar heights in a band split into 2 columns (at the bottom) or 3 roughly square columns (in the middle: left `onePath` → top `lsGo` → middle Corner → bottom `lsGo` → right `onePath`).
3. **Ring (`ringCan`, panels d & e):** Encloses close endpoints inside a two-path W box $M$ via `ringO` (at an end) or `ringP` (in the middle), trying vertical flips and horizontal mirrors.

> **Implementation Details (Section 6 — `Long.lean`):**
> - **Minimum slice thickness:** `abL(U)` $= \max(8, \lceil U/3 \rceil)$.
> - **Ring strip widths (`wsL(U)`):** $[\lfloor U/2 \rfloor, \lfloor U/2 \rfloor + 1, \max(4, \lfloor U/4 \rfloor), \max(4, \lfloor U/4 \rfloor) + 1]$.
> - **Parity helper:** `needC(L, a)` $= 1 - \operatorname{col}(a)$ if `evenB(L)`, else $(L.x_0 + L.y_0) \bmod 2$.
> - **Band / ring heights:** `bandCan` tries $H_0 = \max(4, \max(\Delta y + 1, \lfloor U/3 \rfloor)) + dh$ ($dh \in \{0, 1\}$) with column widths $\ge \max(4, \lceil H/3 \rceil)$; `ringP` keeps bottom cap $a \ge \max(8, \lfloor U/6 \rfloor)$.

---

## 7. Long Narrow Boxes (`narrowPath`, $4 \le \min \le 19$, aspect $> 9/4$)

### Section Overview

`narrowPath` handles elongated boxes ($\alpha > 9/4$) with short side $4 \le U \le 19$, where multi-lane rings would create strips narrower than 4 cells. Orienting the long side vertical ($s_y \le t_y$), it solves a **core block** tightly bracketing $s$ and $t$ and splices recursively tiled Hilbert-like excursions onto the empty ends above and below the core.

### Corner-Edge Splicing, Tiled Excursions, and Full Assembly

![Layer 5 (narrowPath): topological proof of corner-edge splicing (spliceAt), real excTile alternating-mirror tiling on 30x6, and full 5-part narrowPath assembly on 48x8.](figs/fig10_narrow_splice.svg)

1. **Corner-edge splicing (`spliceAt`, panel a):** A corner cell $c$ of any rectangle has exactly two neighbours inside the rectangle: $c'$ (along the cut edge) and $d$ (along the side wall). Every Hamiltonian path whose endpoints differ from $c$ traverses both incident edges of $c$, guaranteeing that $(c, c')$ appears consecutively in the path. Opening $(c, c')$ splices in any Hamiltonian excursion $Q$ on an adjacent box whose endpoints lie adjacent to $c$ and $c'$.
2. **Tiled crinkly excursions (`excTile`, panel b):** To fill an empty even-height strip $U \times H$ from $(0, 0)$ to $(1, 0)$ with short runs, a single near-square `onePath` tile solves $H \le \mathrm{singleMax}(U)$. Larger heights solve a roughly square bottom tile of even height $h_1 \approx U$ via `onePath`, recursively build `excTile(U, H - h1)`, mirror it horizontally, and splice it into the bottom tile's top-right corner edge. Alternating left/right mirrors at every level keeps every tile crinkly and Hilbert-like.
3. **Core + excursion assembly (`nCore` + `nCan`, panel c):**
   - Bracket $s$ and $t$ in a core $[y_0, y_1)$ leaving at least 4 rows below $s$ and 5 rows above $t$ (rounded so any remaining top/bottom strip has even height $\ge \mathrm{minExcH}(U)$).
   - Solve the core with one `stgPath` call when $t_y - s_y \le 12$, or with three stacked blocks (`stgPath` around $s$, `lcGo` middle bridge, `stgPath` around $t$) when $t_y - s_y > 12$.
   - Splice `excTile` onto the core's top-right corner (when $y_1 < V$) and bottom-left corner (when $y_0 > 0$).

> **Implementation Details (Section 7 — `Narrow.lean`):**
> - **Minimum even excursion height:** `minExcH(U)` $= \max(4, \lceil U/3 \rceil)$ rounded up to even ($\le 8$ for $U \le 19$).
> - **Single-tile cap:** `singleMax(U)` $= \min(3U, \max(2 \cdot \mathrm{minExcH}(U), U + \lfloor U/2 \rfloor))$.
> - **Tile height:** $h_0 = U + (U \bmod 2)$; use $\lfloor H/2 \rfloor$ rounded down to even if $H - h_0 < \mathrm{minExcH}(U)$, else $h_0$.
> - **Core rows:** $y_0 = \text{even}(s_y - 4)$ if $s_y \ge \mathrm{minExcH}(U) + 4$ else $0$; $y_1 = t_y + 5 + ((V - t_y - 5) \bmod 2)$ if $t_y + 5 + \mathrm{minExcH}(U) \le V$ else $V$. Far-end splits: $a = s_y + 4 + ((s_y + 4 - y_0) \bmod 2)$, $b = t_y - 3 - ((t_y - 3 - a) \bmod 2)$.

---

## 8. Base-Case Leaf Tables & IPS Fallback

### Section Overview

Recursive calls below the cut thresholds terminate in five finite move-word tables (exported to `ref/data/tables.json` and `ref/c/stgfull_tables.c`), complemented by the standard IPS solver for thin strips ($\min \le 3$) and rare small-box fallbacks ($\min < 20$).

| Table / Solver | Used by | Shapes covered | Required entry invariants |
|---|---|---|---|
| **`tab1`** | Corner (`stPath`) | $4 \le h \le w \le 11$ (1,576 entries) | Valid 1-path `Inv1` cover; max run $\le 6$ cells; exact 2D Hilbert on $4 \times 4$ & $8 \times 8$; Euclidean `PreB 15`, `SufB 15`, `SegB 32`. |
| **`tab2`** | Corner (`case2b`) | Even $c_s \in \{6, 8, 10\}$, $4 \le h \le 11$ (160 entries) | Valid 2-path strip cover; max run $\le 6$ cells; Euclidean `PreB 15`, `SufB 15`, `SegB 32`. |
| **`tabG`** | One-interior (`sLeaf`) | $\max \le 7$, or $\max \le 9 \land \min \le 7$ | Valid 1-path cover; max run $\le 8$ cells (Hilbert-affinity optimized). |
| **`tabZo` / `tabZs`** | Two-path Z & `uturn` | Even, $\max \le 7$ or ($\min \le 7 \land \max \le 8$) | Valid 2-path cover for at least one colour bit $b \in \{0, 1\}$; max run $\le 8$ cells. |
| **`tabW`** | Two-path W (`wSmall`) | Even, $\min \le 9, \max \le 27$ (~20,763 entries) | Valid 2-path cover for some admissible port colouring on all `InvW` leaves & small exceptions; max run $\le 9$ cells. |
| **`ipsBox`** | `min ≤ 3`, rare `min < 20` fallback | All acceptable grids | Standard constructive Itai–Papadimitriou–Szwarcfiter (1982) solver (strip peeling + prime base shapes up to $5 \times 4$). |

> **Alternative to precomputed tables:** Implementations that target the same asymptotic and aesthetic properties without bit-for-bit Lean vector equality can replace `tabG`, `tabZo`/`tabZs`, and `tabW` with a memoized bounded backtracking solver minimizing straight-run length ($\le 6$–$8$ cells) and returning exact Hilbert on $4 \times 4$ and $8 \times 8$.

---

## 9. Proved Guarantees & Implementation Checklist

### Metric Definitions

- **Max straight run:** longest sequence of consecutive cells moving along a single row or column (in cells; $k$ identical moves = $k + 1$ cells).
- **Turn density & average run:** fraction of consecutive move pairs that make a 90° turn (2D Hilbert curve: 75% turns, average run 2.33 cells).
- **Squared Euclidean dilation ($D_2$):** worst-case ratio of squared Euclidean endpoint distance to segment cell count over all contiguous sub-segments $S$ of the path:
  $$D_2(P) = \max_{S \subseteq P} \frac{\|x - y\|_2^2}{|S|},$$
  where $x, y$ are the first and last cells of $S$. For the classic 2D Hilbert curve, $D_2 = 6$. On elongated rectangles of aspect ratio $\alpha = \max(w, h)/\min(w, h)$, every Hamiltonian path satisfies $D_2(P) = \Omega(\alpha)$ because spanning the long side $L$ covers at most $u \cdot L$ cells ($L^2 / (u L) = \alpha$).

### Formally Proved Bounds vs. Measured Performance

All theorems below are formally proved in Lean 4 (`lean/StGilbert/`, standard axioms `[propext, Classical.choice, Quot.sound]` only, zero `sorry`, zero `native_decide`):

| Property | Scope | Proved Bound | Measured (`v5_stable` C, sampled) |
|---|---|---|---|
| **Existence & Exactness** | Every $w \times h$, any distinct $s, t$ | Path exists $\iff$ `IpsAcc`; `stgFull` builds it | 0 diffs across 33,504 paths + 1,852 units |
| **Exact 2D Hilbert** | $2^k \times 2^k$ ($k \ge 2$), $(0,0) \to (2^k-1, 0)$ | Identical to classic 2D Hilbert curve | Exact for all tested $k$ |
| **Max Straight Run** | Corner (`stPath`) | $\le 12$ cells | $4$–$6$ cells |
| | One-interior (`onePath`) | $\le 17$ cells | $4$–$6$ cells |
| | Near-square rules (`stgRules`) | $\le 22$ cells | $4$–$8$ cells |
| | Long boxes ($\min \ge 20$, `stgAll`) | $\le 24$ cells | $5$–$8$ cells |
| | All boxes with $\min \ge 4$ (`stgFull`) | $\le 42$ cells | $4$–$9$ cells |
| **Turn Density / Avg Run** | Corner (`stPath`) | $\ge 40\%$ turns (avg run $< 3.5$) | $\approx 75$–$81\%$ (avg $\approx 2.25$) |
| | One-interior (`onePath`) | $\ge 30\%$ turns (avg run $< 4.33$) | $\approx 75$–$80\%$ (avg $\approx 2.27$) |
| | `stgAll` / `stgRules` / `longPath` | $\ge 25\%$ turns (avg run $< 5.0$) | $\approx 75$–$80\%$ (avg $\approx 2.29$) |
| | Narrow tiles (`excTile`) | $\ge 16.7\%$ turns (avg run $< 7.0$) | $\approx 70$–$84\%$ (avg $\approx 2.30$) |
| **Euclidean Dilation $D_2$** | Corner (`stPath`) | $\le 32$ ($5.33\times$ Hilbert's $6$) | $4.3$–$6.1$ |
| | One-interior (`onePath`) | $\le 44$ ($7.33\times$ Hilbert) | $4.3$–$7.5$ |
| | Near-square ($\min \ge 4$, aspect $\le 9/4$) | $\le 56$ ($9.33\times$ Hilbert) | $4.3$–$10.0$ (squares), up to $14.1$ |
| | All boxes & aspects ($\alpha = \max/\min$) | $\le 94 + 197(1 + \alpha)$ | $9.5$–$23.5$ ($\alpha \in [2.3, 10]$) |

### Practical Implementation Checklist

1. **Integer arithmetic:** All `/` are floor integer division; natural-number subtractions in `midOut` / `clampN` saturate at $0$ (clamp explicitly in signed-integer languages).
2. **Memory management:** In `tCan` and `longPath`, free failed candidate paths immediately before trying the next candidate so peak memory stays $O(w \cdot h)$.
3. **Runtime cover validation (`coverB`):** Verify bounds, endpoints, unit steps, uniqueness, and exact cell count on table lookups — this also filters port colours in `tabW`.
4. **Rebuilding this document:** Run `./docs/build.sh` from the repository root to regenerate all 19 SVG figures via `ref/c/stgfull` and compile `docs/ALGORITHM.md` into `docs/ALGORITHM.html` via `pandoc --mathml` (native offline HTML5 MathML; zero external dependencies).
