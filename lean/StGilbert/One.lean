/-
SPDX-License-Identifier: CC0-1.0
Dedicated to the public domain under CC0 1.0 Universal.
-/
import StGilbert.Corner
import StGilbert.General
import StGilbert.OneLeafData
import Mathlib.Data.Fintype.Prod

/-!
# One interior end: the construction

A Hamiltonian path from `π`, a cell within distance 1 of a corner, to any
cell `x` of a box with both sides at least 4 and aspect at most 3.

Jobs besides the corner jobs of `Corner.lean` (frame: the box at the origin,
`π` next to `(0,0)`; `U`, `V` the sides):

* S: one path from `π` to `x`.
* Z: two paths, even area, `U ≥ V`; port `E1 = (U-1, i)` and port
  `E2 = (i', V-1)` with `i, i' ≤ 1`. The paths run `π → E1`, `E2 → x`
  (pairing H) or `π → E2`, `E1 → x` (pairing V).

Rules (cuts in the middle third of a side; the first valid candidate is
taken; validity uses only the box, `x` and the colour of `π`):

* S sep: a cut with `π` and `x` on different sides; corner job on the `π`
  side to a junction at either end of the cut line, S on the other side.
* S zoom: `x` in `[0,c) × [0,r)`: corner jobs on `[c,U) × [0,V)` and
  `[0,c) × [r,V)`, Z on `[0,c) × [0,r)`; both colour bits are tried.
* S lsplit: `x` in `[0,c) × [r,V)`: corner jobs on `[0,c) × [0,r)` and
  `[c,U) × [0,V)`, S on `[0,c) × [r,V)`.
* S uturn: corner job on `[c,U) × [0,V)`, two-path leaf on `[0,c) × [0,V)`
  with both ports on its right side.
* S sep with the cut in the middle half (fallback).
* Z H / V: a cut separating `x` from `π`: corner job with `π` and one port,
  S with the other port and `x`.
* Z zoom: corner jobs on the right part and the top-left part, Z on the
  rest; vpeel / hpeel cut one part only; wide boxes peel on the right only.

Every rule is tried in the frame and in its transpose (S). Each corner job
is checked against `Inv1` before `stPath` is used, and each leaf against
`coverB`, so a returned path is always a cover (`One.lean` soundness, later
file); the rules are designed so that one is always found (completeness,
later file). Reference: `provable/sz_rule.js`.
-/

namespace StGilbert

/-! ## Frames -/

/-- Canonical coordinates of `p` in `B`: corner `k` of `B` goes to `(0,0)`,
`sw` swaps the axes. -/
def ffr (B : Box) (k : Bool × Bool) (sw : Bool) (p : Cell) : Cell :=
  let x := cond k.1 (B.x0 + B.w - (p.1 + 1)) (p.1 - B.x0)
  let y := cond k.2 (B.y0 + B.h - (p.2 + 1)) (p.2 - B.y0)
  if sw then (y, x) else (x, y)

/-- The cell of `B` with canonical coordinates `q`. -/
def fto (B : Box) (k : Bool × Bool) (sw : Bool) (q : Cell) : Cell :=
  let x := if sw then q.2 else q.1
  let y := if sw then q.1 else q.2
  (cond k.1 (B.x0 + B.w - (x + 1)) (B.x0 + x), cond k.2 (B.y0 + B.h - (y + 1)) (B.y0 + y))

/-- Sides of the canonical copy of `B`. -/
def fU (B : Box) (sw : Bool) : ℕ := if sw then B.h else B.w
def fV (B : Box) (sw : Bool) : ℕ := if sw then B.w else B.h

instance (B : Box) (k : Bool × Bool) (p : Cell) : Decidable (NearC B k p) := by
  unfold NearC; infer_instance

instance (B : Box) : Decidable (ShapeOK B) := by unfold ShapeOK; infer_instance

instance (B : Box) (a b : Cell) : Decidable (Inv1 B a b) := by unfold Inv1; infer_instance

/-- The corner of `B` within distance 1 of `p`, if any. -/
def nearK (B : Box) (p : Cell) : Option (Bool × Bool) :=
  [(false, false), (true, false), (false, true), (true, true)].find? fun k => decide (NearC B k p)

/-- A corner job, solved by `stPath` when its invariant holds. -/
def cGo (B : Box) (a b : Cell) : Option (List Cell) :=
  if Inv1 B a b then some (stPath B a b) else none

/-! ## Shapes and candidates -/

def boxO (U V : ℕ) : Box := ⟨0, 0, U, V⟩

def evenB (B : Box) : Prop := B.w * B.h % 2 = 0

instance (B : Box) : Decidable (evenB B) := by unfold evenB; infer_instance

/-- Cut positions in the middle third of a side of length `L`. -/
def midR (L : ℕ) : List ℕ :=
  (List.range (L + 1)).filter fun c => decide (4 ≤ c ∧ c + 4 ≤ L ∧ L ≤ 3 * c ∧ 3 * c ≤ 2 * L)

/-- Cut positions in the middle half (the fallback separation). -/
def halfR (L : ℕ) : List ℕ :=
  (List.range (L + 1)).filter fun c => decide (4 ≤ c ∧ c + 4 ≤ L ∧ L ≤ 4 * c ∧ 4 * c ≤ 3 * L)

/-- Middle-out sequence covering `0 .. L`. -/
def midOut (L : ℕ) : List ℕ :=
  (List.range (L + 1)).flatMap fun d => [L / 2 - d, L / 2 + d + 1]

theorem mem_midOut {L c : ℕ} (hc : c ≤ L) : c ∈ midOut L := by
  unfold midOut
  rw [List.mem_flatMap]
  by_cases h : c ≤ L / 2
  · refine ⟨L / 2 - c, List.mem_range.2 (by omega), ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false]; left; omega
  · refine ⟨c - L / 2 - 1, List.mem_range.2 (by omega), ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false]; right; omega

def midROrd (L : ℕ) : List ℕ :=
  (midOut L).filter fun c => decide (4 ≤ c ∧ c + 4 ≤ L ∧ L ≤ 3 * c ∧ 3 * c ≤ 2 * L)

def halfROrd (L : ℕ) : List ℕ :=
  (midOut L).filter fun c => decide (4 ≤ c ∧ c + 4 ≤ L ∧ L ≤ 4 * c ∧ 4 * c ≤ 3 * L)

def midREvenOrd (L : ℕ) : List ℕ :=
  (midROrd L).filter (fun c => decide (c % 2 = 0)) ++
    (midROrd L).filter (fun c => decide (c % 2 ≠ 0))

theorem mem_midROrd {L c : ℕ} : c ∈ midROrd L ↔ c ∈ midR L := by
  unfold midROrd midR
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
  exact ⟨fun ⟨_, h⟩ => ⟨by omega, h⟩, fun ⟨_, h⟩ => ⟨mem_midOut (by omega), h⟩⟩

theorem mem_halfROrd {L c : ℕ} : c ∈ halfROrd L ↔ c ∈ halfR L := by
  unfold halfROrd halfR
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
  exact ⟨fun ⟨_, h⟩ => ⟨by omega, h⟩, fun ⟨_, h⟩ => ⟨mem_midOut (by omega), h⟩⟩

theorem mem_midREvenOrd {L c : ℕ} : c ∈ midREvenOrd L ↔ c ∈ midR L := by
  unfold midREvenOrd
  simp only [List.mem_append, List.mem_filter, decide_eq_true_eq, mem_midROrd]
  constructor
  · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  · intro h; by_cases he : c % 2 = 0 <;> [exact Or.inl ⟨h, he⟩; exact Or.inr ⟨h, he⟩]

/-- The cell of `a`, `b` with colour `k` (`a` if it has it). -/
def pickC (a b : Cell) (k : ℕ) : Cell := if col a = k then a else b

/-- One-path leaf boxes (`tabG`, either orientation). -/
def sLeaf (U V : ℕ) : Prop := max U V ≤ 7 ∨ (max U V ≤ 9 ∧ min U V ≤ 7)

/-- Two-path leaf boxes. -/
def zLeaf (U V : ℕ) : Prop := max U V ≤ 7 ∨ (min U V ≤ 7 ∧ max U V ≤ 8)

instance (U V : ℕ) : Decidable (sLeaf U V) := by unfold sLeaf; infer_instance
instance (U V : ℕ) : Decidable (zLeaf U V) := by unfold zLeaf; infer_instance

/-! ## Two-path leaves -/

/-- Ports of the leaf table for colour bit `bit`: `opp` (Z leaf) or the
U-turn arrangement. -/
def zPorts (opp : Bool) (w h : ℕ) (pi x : Cell) (bit : ℕ) : Cell × Cell :=
  let c1 := if col x = col pi then 1 - col pi else bit
  let c2 := if col x = col pi then 1 - col pi else 1 - bit
  (pickC (w - 1, 0) (w - 1, 1) c1,
   if opp then pickC (0, h - 1) (1, h - 1) c2 else pickC (w - 1, h - 1) (w - 1, h - 2) c2)

/-- Two-path result: `(P1, P2, t)`, `P1` from `π`, `P2` to `x`; `t = false`:
`P1` ends at the first port and `P2` starts at the second; `t = true`: the
other way round. -/
abbrev ZRes := List Cell × List Cell × Bool

/-- End pairs of a two-path result with flag `t` and ports `p1`, `p2`. -/
def zJ (t : Bool) (pi x p1 p2 : Cell) : List (Cell × Cell) :=
  [(pi, if t then p2 else p1), (if t then p1 else p2, x)]

/-- Stored two-path cover of the leaf `w × h` at the origin with ports
`p1`, `p2`, checked by `coverB`. -/
def zLeafT (opp : Bool) (w h : ℕ) (pi x p1 p2 : Cell) : Option ZRes :=
  let tab := if opp then OneLeafData.tabZo else OneLeafData.tabZs
  ((tab.lookup (w * 32 + h)).bind fun rows => rows.lookup (key5 pi x)).bind fun e =>
    if zPorts opp w h pi x e.1 = (p1, p2) then
      let t := e.2.1
      let P1 := decode e.2.2.1 pi e.2.2.2.1
      let P2 := decode (w * h - e.2.2.1 - 2) (if t then p1 else p2) e.2.2.2.2
      if coverB (boxO w h) (zJ t pi x p1 p2) [P1, P2] then
        some (P1, P2, t)
      else none
    else none

/-! ## S rules in the canonical frame -/

inductive SStep
  | sep (c j : ℕ)
  | zoom (c r : ℕ)
  | lsplit (c r a b : ℕ)
  | uturn (c : ℕ)
  deriving Repr

/-- Validity of a step on the box `U × V` at the origin. -/
def sValid (U V : ℕ) (pi x : Cell) : SStep → Prop
  | .sep c j => c ≤ x.1 ∧ ShapeOK ⟨0, 0, c, V⟩ ∧ ShapeOK ⟨c, 0, U - c, V⟩ ∧ (c, j) ≠ x ∧
      Compat ⟨0, 0, c, V⟩ pi (c - 1, j) ∧ Compat ⟨c, 0, U - c, V⟩ (c, j) x
  | .zoom c r => x.1 < c ∧ x.2 < r ∧ ShapeOK ⟨0, 0, c, r⟩ ∧ ShapeOK ⟨c, 0, U - c, V⟩ ∧
      ShapeOK ⟨0, r, c, V - r⟩ ∧ evenB ⟨0, 0, c, r⟩ ∧
      (evenB (boxO U V) → evenB ⟨c, 0, U - c, V⟩ ∧ evenB ⟨0, r, c, V - r⟩) ∧
      x ≠ (c - 1, 0) ∧ x ≠ (c - 1, 1) ∧ x ≠ (0, r - 1) ∧ x ≠ (1, r - 1)
  | .lsplit c r a b => x.1 < c ∧ r ≤ x.2 ∧ ShapeOK ⟨0, 0, c, r⟩ ∧ ShapeOK ⟨c, 0, U - c, V⟩ ∧
      ShapeOK ⟨0, r, c, V - r⟩ ∧ (c - 1, V - 1 - b) ≠ x ∧
      Compat ⟨0, 0, c, r⟩ pi (c - 1, a) ∧ Compat ⟨c, 0, U - c, V⟩ (c, a) (c, V - 1 - b) ∧
      Compat ⟨0, r, c, V - r⟩ (c - 1, V - 1 - b) x
  | .uturn c => x.1 < c ∧ zLeaf c V ∧ ShapeOK ⟨0, 0, c, V⟩ ∧ ShapeOK ⟨c, 0, U - c, V⟩ ∧
      evenB ⟨0, 0, c, V⟩ ∧ (evenB (boxO U V) → evenB ⟨c, 0, U - c, V⟩) ∧
      x ≠ (c - 1, 0) ∧ x ≠ (c - 1, 1) ∧ x ≠ (c - 1, V - 1) ∧ x ≠ (c - 1, V - 2)

instance (U V : ℕ) (pi x : Cell) (s : SStep) : Decidable (sValid U V pi x s) := by
  cases s <;> unfold sValid <;> infer_instance

/-- Candidate steps of the frame `U × V`, by rule. -/
def sepC (U V : ℕ) (R : ℕ → List ℕ) : List SStep :=
  (R U).flatMap fun c => [0, 1, V - 1, V - 2].map fun j => SStep.sep c j
def zoomC (U V : ℕ) : List SStep :=
  (midR U).flatMap fun c => (midR V).map fun r => SStep.zoom c r
def lsplitC (U V : ℕ) : List SStep :=
  (midR U).flatMap fun c => (midR V).flatMap fun r =>
    [(0, 0), (0, 1), (1, 0), (1, 1)].map fun ab => SStep.lsplit c r ab.1 ab.2
def uturnC (U : ℕ) : List SStep := ((List.range (U + 1)).filter fun c => decide (4 ≤ c)).map SStep.uturn

/-- All candidates, the frame (`false`) and its transpose (`true`), rule by
rule. -/
def sCands (U V : ℕ) : List (Bool × SStep) :=
  ((sepC U V midR).map (false, ·)) ++ ((sepC V U midR).map (true, ·)) ++
  ((zoomC U V).map (false, ·)) ++ ((zoomC V U).map (true, ·)) ++
  ((lsplitC U V).map (false, ·)) ++ ((lsplitC V U).map (true, ·)) ++
  ((uturnC U).map (false, ·)) ++ ((uturnC V).map (true, ·)) ++
  ((sepC U V halfR).map (false, ·)) ++ ((sepC V U halfR).map (true, ·))

def zoomCOrd (U V : ℕ) : List SStep :=
  (midROrd U).flatMap fun c => (midROrd V).map fun r => SStep.zoom c r

def lsplitCOrd (U V : ℕ) : List SStep :=
  (midREvenOrd U).flatMap fun c => (midROrd V).flatMap fun r =>
    [(0, 0), (0, 1), (1, 0), (1, 1)].map fun ab => SStep.lsplit c r ab.1 ab.2

/-- Stable Hilbert-interpolating candidate order for `sPlan`: middle-out cuts,
long side first, and 3-piece L-split first on near-square boxes (`2 max ≤ 3 min`). -/
def sCandsOrd (U V : ℕ) : List (Bool × SStep) :=
  let sepM_F := (sepC U V midROrd).map (false, ·)
  let sepM_T := (sepC V U midROrd).map (true, ·)
  let z_F := (zoomCOrd U V).map (false, ·)
  let z_T := (zoomCOrd V U).map (true, ·)
  let ls_F := (lsplitCOrd U V).map (false, ·)
  let ls_T := (lsplitCOrd V U).map (true, ·)
  let u_F := (uturnC U).map (false, ·)
  let u_T := (uturnC V).map (true, ·)
  let sepH_F := (sepC U V halfROrd).map (false, ·)
  let sepH_T := (sepC V U halfROrd).map (true, ·)
  if 2 * max U V ≤ 3 * min U V then
    if U < V then
      ls_F ++ ls_T ++ sepM_T ++ sepM_F ++ z_T ++ z_F ++ u_F ++ u_T ++ sepH_F ++ sepH_T
    else
      ls_T ++ ls_F ++ sepM_F ++ sepM_T ++ z_F ++ z_T ++ u_F ++ u_T ++ sepH_F ++ sepH_T
  else if U < V then
    sepM_T ++ sepM_F ++ z_T ++ z_F ++ ls_T ++ ls_F ++ u_T ++ u_F ++ sepH_T ++ sepH_F
  else
    sepM_F ++ sepM_T ++ z_F ++ z_T ++ ls_F ++ ls_T ++ u_F ++ u_T ++ sepH_F ++ sepH_T

theorem mem_sepC_midROrd {U V : ℕ} {s : SStep} :
    s ∈ sepC U V midROrd ↔ s ∈ sepC U V midR := by
  simp only [sepC, List.mem_flatMap, List.mem_map, mem_midROrd]

theorem mem_sepC_halfROrd {U V : ℕ} {s : SStep} :
    s ∈ sepC U V halfROrd ↔ s ∈ sepC U V halfR := by
  simp only [sepC, List.mem_flatMap, List.mem_map, mem_halfROrd]

theorem mem_zoomCOrd {U V : ℕ} {s : SStep} : s ∈ zoomCOrd U V ↔ s ∈ zoomC U V := by
  simp only [zoomCOrd, zoomC, List.mem_flatMap, List.mem_map, mem_midROrd]

theorem mem_lsplitCOrd {U V : ℕ} {s : SStep} : s ∈ lsplitCOrd U V ↔ s ∈ lsplitC U V := by
  simp only [lsplitCOrd, lsplitC, List.mem_flatMap, List.mem_map, mem_midREvenOrd, mem_midROrd]

theorem mem_sCandsOrd {U V : ℕ} {os : Bool × SStep} :
    os ∈ sCandsOrd U V ↔ os ∈ sCands U V := by
  unfold sCandsOrd sCands
  dsimp only
  split_ifs <;>
  simp only [List.mem_append, List.mem_map, mem_sepC_midROrd, mem_sepC_halfROrd,
    mem_zoomCOrd, mem_lsplitCOrd] <;>
  (constructor <;>
    (intro h; rcases h with (((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) <;> simp [h]))

def sValidO (U V : ℕ) (pi x : Cell) (os : Bool × SStep) : Bool :=
  if os.1 then decide (sValid V U pi.swap x.swap os.2) else decide (sValid U V pi x os.2)

def sPlan (U V : ℕ) (pi x : Cell) : Option (Bool × SStep) := (sCandsOrd U V).find? (sValidO U V pi x)

section Run
variable (go : Box → Cell → Cell → Option (List Cell))
  (goZ : Box → Cell → Cell → Cell → Cell → Option ZRes)

/-- Junction cells of the S zoom and the U-turn for colour bit `a`: the ends
`zbG1` (bottom) and `zbG2` (top) of the corner job on the right part, and the
end `zbH2` of the corner job on the top-left part next to the quadrant. -/
def zbG1 (c a : ℕ) : Cell := pickC (c, 0) (c, 1) a

def zbG2 (U V c a : ℕ) : Cell :=
  pickC (c, V - 1) (c, V - 2) (if evenB ⟨c, 0, U - c, V⟩ then 1 - a else a)

def zbH2 (U V c r a : ℕ) : Cell :=
  pickC (0, r) (1, r)
    (if evenB ⟨0, r, c, V - r⟩ then 1 - col (c - 1, (zbG2 U V c a).2) else col (c - 1, (zbG2 U V c a).2))

/-- The S zoom for colour bit `a`: corner jobs on the right part and the
top-left part, Z on the quadrant. -/
def sZoomBit (U V : ℕ) (pi x : Cell) (c r a : ℕ) : Option (List Cell) :=
  (cGo ⟨c, 0, U - c, V⟩ (zbG1 c a) (zbG2 U V c a)).bind fun PR =>
    (cGo ⟨0, r, c, V - r⟩ (c - 1, (zbG2 U V c a).2) (zbH2 U V c r a)).bind fun PT =>
      (goZ ⟨0, 0, c, r⟩ pi x (c - 1, (zbG1 c a).2) ((zbH2 U V c r a).1, r - 1)).map fun z =>
        if z.2.2 then z.1 ++ PT.reverse ++ PR.reverse ++ z.2.1 else z.1 ++ PR ++ PT ++ z.2.1

/-- The U-turn for colour bit `a`. -/
def sUturnBit (U V : ℕ) (pi x : Cell) (c a : ℕ) : Option (List Cell) :=
  (cGo ⟨c, 0, U - c, V⟩ (zbG1 c a) (zbG2 U V c a)).bind fun PR =>
    (zLeafT false c V pi x (c - 1, (zbG1 c a).2) (c - 1, (zbG2 U V c a).2)).map fun z =>
      if z.2.2 then z.1 ++ PR.reverse ++ z.2.1 else z.1 ++ PR ++ z.2.1

/-- Run a valid step on the box `U × V` at the origin. -/
def sRun (U V : ℕ) (pi x : Cell) : SStep → Option (List Cell)
  | .sep c j => (cGo ⟨0, 0, c, V⟩ pi (c - 1, j)).bind fun P =>
      (go ⟨c, 0, U - c, V⟩ (c, j) x).map fun Q => P ++ Q
  | .zoom c r => sZoomBit goZ U V pi x c r 0 <|> sZoomBit goZ U V pi x c r 1
  | .lsplit c r a b => (cGo ⟨0, 0, c, r⟩ pi (c - 1, a)).bind fun P1 =>
      (cGo ⟨c, 0, U - c, V⟩ (c, a) (c, V - 1 - b)).bind fun P2 =>
        (go ⟨0, r, c, V - r⟩ (c - 1, V - 1 - b) x).map fun P3 => P1 ++ P2 ++ P3
  | .uturn c => sUturnBit U V pi x c 0 <|> sUturnBit U V pi x c 1

/-- One S step on the box `U × V` at the origin with `π` next to `(0,0)`. -/
def sCan (U V : ℕ) (pi x : Cell) : Option (List Cell) :=
  if sLeaf U V then leafG (boxO U V) pi x
  else match sPlan U V pi x with
    | some (false, s) => sRun go goZ U V pi x s
    | some (true, s) => (sRun go goZ V U pi.swap x.swap s).map (List.map Prod.swap)
    | none => none

/-- One S step on any box: corner shortcut when `Inv1` holds, otherwise move to
the frame of `π`'s corner. -/
def sStep (B : Box) (pi x : Cell) : Option (List Cell) :=
  if ¬ B.mem x then none
  else if Inv1 B pi x then some (stPath B pi x)
  else match nearK B pi with
    | none => none
    | some k => (sCan go goZ B.w B.h (ffr B k false pi) (ffr B k false x)).map (List.map (fto B k false))

/-! ## Z rules in the canonical frame -/

end Run

inductive ZStep
  | hsplit (r : ℕ)
  | vsplit (c : ℕ)
  | zoom (c r : ℕ)
  | vpeel (c : ℕ)
  | hpeel (r : ℕ)
  deriving Repr

/-- Boxes too wide for a horizontal cut or a zoom. -/
def zWide (U V : ℕ) : Prop := 3 * V < 2 * U ∨ V < 8

instance (U V : ℕ) : Decidable (zWide U V) := by unfold zWide; infer_instance

/-- Validity of a Z step on `U × V` (geometry only). -/
def zValid (U V : ℕ) (x : Cell) : ZStep → Prop
  | .hsplit r => ¬ zWide U V ∧ r ≤ x.2 ∧ evenB ⟨0, 0, U, r⟩ ∧ ShapeOK ⟨0, 0, U, r⟩ ∧
      ShapeOK ⟨0, r, U, V - r⟩
  | .vsplit c => c ≤ x.1 ∧ evenB ⟨0, 0, c, V⟩ ∧ ShapeOK ⟨0, 0, c, V⟩ ∧ ShapeOK ⟨c, 0, U - c, V⟩
  | .zoom c r => ¬ zWide U V ∧ x.1 < c ∧ x.2 < r ∧ ShapeOK ⟨0, 0, c, r⟩ ∧
      ShapeOK ⟨c, 0, U - c, V⟩ ∧ ShapeOK ⟨0, r, c, V - r⟩ ∧ evenB ⟨0, 0, c, r⟩ ∧
      evenB ⟨c, 0, U - c, V⟩ ∧ evenB ⟨0, r, c, V - r⟩ ∧
      x ≠ (c - 1, 0) ∧ x ≠ (c - 1, 1) ∧ x ≠ (0, r - 1) ∧ x ≠ (1, r - 1)
  | .vpeel c => x.1 < c ∧ ShapeOK ⟨0, 0, c, V⟩ ∧ ShapeOK ⟨c, 0, U - c, V⟩ ∧
      evenB ⟨0, 0, c, V⟩ ∧ evenB ⟨c, 0, U - c, V⟩ ∧ x ≠ (c - 1, 0) ∧ x ≠ (c - 1, 1)
  | .hpeel r => ¬ zWide U V ∧ x.2 < r ∧ ShapeOK ⟨0, 0, U, r⟩ ∧ ShapeOK ⟨0, r, U, V - r⟩ ∧
      evenB ⟨0, 0, U, r⟩ ∧ evenB ⟨0, r, U, V - r⟩ ∧ x ≠ (0, r - 1) ∧ x ≠ (1, r - 1)

instance (U V : ℕ) (x : Cell) (s : ZStep) : Decidable (zValid U V x s) := by
  cases s <;> unfold zValid <;> infer_instance

def zCands (U V : ℕ) : List ZStep :=
  ((midR V).map ZStep.hsplit) ++ ((midR U).map ZStep.vsplit) ++
  ((midR U).flatMap fun c => (midR V).map fun r => ZStep.zoom c r) ++
  ((midR U).map ZStep.vpeel) ++ ((midR V).map ZStep.hpeel)

def zCandsOrd (U V : ℕ) : List ZStep :=
  ((midROrd V).map ZStep.hsplit) ++ ((midROrd U).map ZStep.vsplit) ++
  ((midROrd U).flatMap fun c => (midROrd V).map fun r => ZStep.zoom c r) ++
  ((midROrd U).map ZStep.vpeel) ++ ((midROrd V).map ZStep.hpeel)

theorem mem_zCandsOrd {U V : ℕ} {s : ZStep} : s ∈ zCandsOrd U V ↔ s ∈ zCands U V := by
  unfold zCandsOrd zCands
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, mem_midROrd]

def zPlan (U V : ℕ) (x : Cell) : Option ZStep := (zCandsOrd U V).find? fun s => decide (zValid U V x s)

section RunZ
variable (go : Box → Cell → Cell → Option (List Cell))
  (goZ : Box → Cell → Cell → Cell → Cell → Option ZRes)

/-- Run a valid Z step on `U × V` with ports `E1` (right side) and `E2`
(top side). -/
def zRun (U V : ℕ) (pi x E1 E2 : Cell) : ZStep → Option ZRes
  | .hsplit r => (cGo ⟨0, 0, U, r⟩ pi E1).bind fun A =>
      (go ⟨0, r, U, V - r⟩ E2 x).map fun P => (A, P, false)
  | .vsplit c => (cGo ⟨0, 0, c, V⟩ pi E2).bind fun A =>
      (go ⟨c, 0, U - c, V⟩ E1 x).map fun P => (A, P, true)
  | .zoom c r =>
      let f1 := pickC (c - 1, 0) (c - 1, 1) (col E1)
      let f2 := pickC (0, r - 1) (1, r - 1) (col E2)
      (cGo ⟨c, 0, U - c, V⟩ (c, f1.2) E1).bind fun PR =>
        (cGo ⟨0, r, c, V - r⟩ E2 (f2.1, r)).bind fun PT =>
          (goZ ⟨0, 0, c, r⟩ pi x f1 f2).map fun z =>
            if z.2.2 then (z.1 ++ PT.reverse, PR.reverse ++ z.2.1, true)
            else (z.1 ++ PR, PT ++ z.2.1, false)
  | .vpeel c =>
      let f1 := pickC (c - 1, 0) (c - 1, 1) (col E1)
      (cGo ⟨c, 0, U - c, V⟩ (c, f1.2) E1).bind fun PR =>
        (goZ ⟨0, 0, c, V⟩ pi x f1 E2).map fun z =>
          if z.2.2 then (z.1, PR.reverse ++ z.2.1, true) else (z.1 ++ PR, z.2.1, false)
  | .hpeel r =>
      let f2 := pickC (0, r - 1) (1, r - 1) (col E2)
      (cGo ⟨0, r, U, V - r⟩ E2 (f2.1, r)).bind fun PT =>
        (goZ ⟨0, 0, U, r⟩ pi x E1 f2).map fun z =>
          if z.2.2 then (z.1 ++ PT.reverse, z.2.1, true) else (z.1, PT ++ z.2.1, false)

/-- One Z step on `U × V` at the origin (`U ≥ V`), ports `E1`, `E2`. -/
def zCan (U V : ℕ) (pi x E1 E2 : Cell) : Option ZRes :=
  if zLeaf U V then zLeafT true U V pi x E1 E2
  else match zPlan U V x with
    | some s => zRun go goZ U V pi x E1 E2 s
    | none => none

/-- One Z step on any box: frame at `π`'s corner with the long side first;
the ports are matched to the right side and the top side. The flag of the
result refers to the argument order `e1`, `e2`. -/
def zStep (Q : Box) (pi x e1 e2 : Cell) : Option ZRes :=
  if ¬ (Q.mem x ∧ Q.mem e1 ∧ Q.mem e2) then none
  else match nearK Q pi with
  | none => none
  | some k =>
    let sw := decide (Q.w < Q.h)
    let U := fU Q sw
    let V := fV Q sw
    let a := ffr Q k sw e1
    let b := ffr Q k sw e2
    let g := List.map (fto Q k sw)
    if a.1 + 1 = U ∧ a.2 ≤ 1 ∧ b.2 + 1 = V ∧ b.1 ≤ 1 then
      (zCan go goZ U V (ffr Q k sw pi) (ffr Q k sw x) a b).map fun z => (g z.1, g z.2.1, z.2.2)
    else if b.1 + 1 = U ∧ b.2 ≤ 1 ∧ a.2 + 1 = V ∧ a.1 ≤ 1 then
      (zCan go goZ U V (ffr Q k sw pi) (ffr Q k sw x) b a).map fun z => (g z.1, g z.2.1, !z.2.2)
    else none

end RunZ

/-! ## The construction -/

mutual
def sGo : ℕ → Box → Cell → Cell → Option (List Cell)
  | 0, _, _, _ => none
  | n + 1, B, pi, x => sStep (sGo n) (zGo n) B pi x
def zGo : ℕ → Box → Cell → Cell → Cell → Cell → Option ZRes
  | 0, _, _, _, _, _ => none
  | n + 1, Q, pi, x, e1, e2 => zStep (sGo n) (zGo n) Q pi x e1 e2
end

/-- Hamiltonian path from `π` (next to a corner) to `x`. -/
def onePath (B : Box) (pi x : Cell) : Option (List Cell) := sGo (B.w + B.h) B pi x

end StGilbert
