/-
SPDX-License-Identifier: CC0-1.0
Dedicated to the public domain under CC0 1.0 Universal.
-/
import StGilbert.Two

/-!
# Both ends interior: the one-path job (T)

A T job: the box `U × V` at the origin and two ends `s`, `t`. Each step
works in a frame of the box (`ffr`, `fto` of `One.lean`) and returns one path
from `s` to `t`:

* sep (frame transposed or not): a vertical cut `c` (any position with
  parts at least 4 wide) with the ends on
  different sides, a junction row `j` (cells `(c-1, j)` and `(c, j)` next
  to a corner of each part); one-interior jobs (`onePath`) from the junction
  cells to the ends.
* zoom (frame of corner `k`): the ends in the quadrant `[0,c) × [0,r)`, a W
  job there (layout O, its port A next to `R1`, port B next to `R2` for
  split `false`, the other way round for `true`); corner jobs on the outer
  boxes `R1`, `R2`, chained through two meeting cells; the colour bit `a`
  fixes the first port.
* U-turn (frame with the ends right of the cut): a corner job on the left
  part between its two right corners, the right part split by a horizontal
  cut `r` into two one-interior jobs from the two ports on its left side.

The steps are tried in a fixed order and the first that returns a path is
taken. Cuts may be anywhere with parts at least 4 wide (`tCuts`); the jobs check the
parts' shapes. Reference: `provable/tt_rule.js`.
-/

namespace StGilbert.Two

/-! ## Steps -/

inductive TStep
  | sep (sw : Bool) (c j : ℕ)
  | zoom (k : Bool × Bool) (c r : ℕ) (sp a : Bool)
  | uturn (k : Bool × Bool) (sw : Bool) (c r : ℕ) (a : Bool)
  deriving Repr, DecidableEq

/-- The frame of a step. -/
def TStep.frame : TStep → (Bool × Bool) × Bool
  | .sep sw _ _ => ((false, false), sw)
  | .zoom k _ _ _ _ => (k, false)
  | .uturn k sw _ _ _ => (k, sw)

section RunT

/-- A sep in the frame: box `U × V` at the origin, vertical cut `c`,
junction row `j`. -/
def tSep (U V : ℕ) (s t : Cell) (c j : ℕ) : Option (List Cell) :=
  if s.1 < c ∧ c ≤ t.1 then
    (oneJob ⟨0, 0, c, V⟩ (c - 1, j) s true).bind fun P1 =>
      (oneJob ⟨c, 0, U - c, V⟩ (c, j) t false).map fun P2 => P1 ++ P2
  else if t.1 < c ∧ c ≤ s.1 then
    (oneJob ⟨c, 0, U - c, V⟩ (c, j) s true).bind fun P1 =>
      (oneJob ⟨0, 0, c, V⟩ (c - 1, j) t false).map fun P2 => P1 ++ P2
  else none

/-- A zoom in the frame: quadrant `c × r` at the origin. -/
def tZoom (n : ℕ) (U V : ℕ) (s t : Cell) (c r : ℕ) (sp a : Bool) : Option (List Cell) :=
  if ¬ (s.1 < c ∧ s.2 < r ∧ t.1 < c ∧ t.2 < r) then none else
  if sp = false then
    -- R1 right (full height), R2 top left; port A next to R1, port B next to R2
    let R1 : Box := ⟨c, 0, U - c, V⟩
    let R2 : Box := ⟨0, r, c, V - r⟩
    let pa := pickC (c - 1, 0) (c - 1, 1) (if a then 0 else 1)
    let j1 : Cell := (c, pa.2)
    let g := pickC (c, V - 1) (c, V - 2) (if evenB R1 then 1 - col j1 else col j1)
    let h1 : Cell := (c - 1, g.2)
    let j2 := pickC (0, r) (1, r) (if evenB R2 then 1 - col h1 else col h1)
    let pb : Cell := (j2.1, r - 1)
    (cGo R1 j1 g).bind fun P1 => (cGo R2 h1 j2).bind fun P2 =>
      (wGo n false c r s t pa pb).map fun z =>
        if z.2.2 then z.1 ++ P2.reverse ++ P1.reverse ++ z.2.1 else z.1 ++ P1 ++ P2 ++ z.2.1
  else
    -- R1 top (full width), R2 bottom right; port B next to R1, port A next to R2
    let R1 : Box := ⟨0, r, U, V - r⟩
    let R2 : Box := ⟨c, 0, U - c, r⟩
    let pb := pickC (0, r - 1) (1, r - 1) (if a then 0 else 1)
    let j1 : Cell := (pb.1, r)
    let g := pickC (U - 1, r) (U - 2, r) (if evenB R1 then 1 - col j1 else col j1)
    let h1 : Cell := (g.1, r - 1)
    let j2 := pickC (c, 0) (c, 1) (if evenB R2 then 1 - col h1 else col h1)
    let pa : Cell := (c - 1, j2.2)
    (cGo R1 j1 g).bind fun P1 => (cGo R2 h1 j2).bind fun P2 =>
      (wGo n false c r s t pa pb).map fun z =>
        if z.2.2 then z.1 ++ P1 ++ P2 ++ z.2.1 else z.1 ++ P2.reverse ++ P1.reverse ++ z.2.1

/-- A U-turn in the frame: the ends right of the vertical cut `c`, split by
the horizontal cut `r`. -/
def tUturn (U V : ℕ) (s t : Cell) (c r : ℕ) (a : Bool) : Option (List Cell) :=
  if ¬ (c ≤ s.1 ∧ c ≤ t.1) then none else
  let Rs : Box := ⟨0, 0, c, V⟩
  let m0 := pickC (c, 0) (c, 1) (if a then 0 else 1)
  let k0 : Cell := (c - 1, m0.2)
  let k1 := pickC (c - 1, V - 1) (c - 1, V - 2) (if evenB Rs then 1 - col k0 else col k0)
  let m1 : Cell := (c, k1.2)
  let B0 : Box := ⟨c, 0, U - c, r⟩
  let B1 : Box := ⟨c, r, U - c, V - r⟩
  (cGo Rs k0 k1).bind fun PC =>
    if s.2 < r ∧ r ≤ t.2 then
      (oneJob B0 m0 s true).bind fun P0 => (oneJob B1 m1 t false).map fun P1 => P0 ++ PC ++ P1
    else if t.2 < r ∧ r ≤ s.2 then
      (oneJob B1 m1 s true).bind fun P1 => (oneJob B0 m0 t false).map fun P0 => P1 ++ PC.reverse ++ P0
    else none

/-- Run a step: move to its frame, run there, map the path back. -/
def tRun (n : ℕ) (U V : ℕ) (s t : Cell) (st : TStep) : Option (List Cell) :=
  let k := st.frame.1
  let sw := st.frame.2
  let B := boxO U V
  let s' := ffr B k sw s
  let t' := ffr B k sw t
  let U' := fU B sw
  let V' := fV B sw
  let res := match st with
    | .sep _ c j => tSep U' V' s' t' c j
    | .zoom _ c r sp a => tZoom n U' V' s' t' c r sp a
    | .uturn _ _ c r a => tUturn U' V' s' t' c r a
  res.map (List.map (fto B k sw))

/-- Cut positions leaving both parts at least 4 wide (T steps use any of
them; the parts' shapes are checked by the jobs). -/
def tCuts (L : ℕ) : List ℕ := (List.range L).filter fun c => decide (4 ≤ c ∧ c + 4 ≤ L)

def tCutsOrd (L : ℕ) : List ℕ := (midOut L).filter fun c => decide (4 ≤ c ∧ c + 4 ≤ L)

theorem mem_tCutsOrd {L c : ℕ} : c ∈ tCutsOrd L ↔ c ∈ tCuts L := by
  unfold tCutsOrd tCuts
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
  exact ⟨fun ⟨_, h⟩ => ⟨by omega, h⟩, fun ⟨_, h⟩ => ⟨mem_midOut (by omega), h⟩⟩

def tCutsCenterGood (L W : ℕ) : List ℕ :=
  (midOut L).filter fun c =>
    decide (4 ≤ c ∧ c + 4 ≤ L ∧ 3 * L ≤ 8 * c ∧ 8 * c ≤ 5 * L ∧
      ShapeOK ⟨0, 0, c, W⟩ ∧ ShapeOK ⟨0, 0, L - c, W⟩)

def tCutsOtherGood (L W : ℕ) : List ℕ :=
  (midOut L).filter fun c =>
    decide (4 ≤ c ∧ c + 4 ≤ L ∧ ¬ (3 * L ≤ 8 * c ∧ 8 * c ≤ 5 * L) ∧
      ShapeOK ⟨0, 0, c, W⟩ ∧ ShapeOK ⟨0, 0, L - c, W⟩)

def tCutsThin (L W : ℕ) : List ℕ :=
  (midOut L).filter fun c =>
    decide (4 ≤ c ∧ c + 4 ≤ L ∧ ¬ (ShapeOK ⟨0, 0, c, W⟩ ∧ ShapeOK ⟨0, 0, L - c, W⟩))

theorem mem_tCuts_partition {L W c : ℕ} (hc : c ∈ tCuts L) :
    c ∈ tCutsCenterGood L W ∨ c ∈ tCutsOtherGood L W ∨ c ∈ tCutsThin L W := by
  unfold tCuts at hc
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hc
  have hm := mem_midOut (L := L) (c := c) (by omega)
  unfold tCutsCenterGood tCutsOtherGood tCutsThin
  simp only [List.mem_filter, decide_eq_true_eq]
  by_cases hsh : ShapeOK ⟨0, 0, c, W⟩ ∧ ShapeOK ⟨0, 0, L - c, W⟩
  · by_cases hmid : 3 * L ≤ 8 * c ∧ 8 * c ≤ 5 * L
    · exact Or.inl ⟨hm, hc.2.1, hc.2.2, hmid.1, hmid.2, hsh.1, hsh.2⟩
    · exact Or.inr (Or.inl ⟨hm, hc.2.1, hc.2.2, hmid, hsh.1, hsh.2⟩)
  · exact Or.inr (Or.inr ⟨hm, hc.2.1, hc.2.2, hsh⟩)

/-- The candidate steps, in order: seps, zooms, U-turns. -/
def tCands (U V : ℕ) : List TStep :=
  let fr : List ((Bool × Bool) × Bool) :=
    [((false, false), false), ((true, false), false), ((false, true), false), ((true, true), false),
     ((false, false), true), ((true, false), true), ((false, true), true), ((true, true), true)]
  let Ls (sw : Bool) := if sw then V else U
  let Ws (sw : Bool) := if sw then U else V
  ([false, true].flatMap fun sw => (tCuts (Ls sw)).flatMap fun c =>
      [0, 1, Ws sw - 1, Ws sw - 2].map fun j => TStep.sep sw c j) ++
  ([(false, false), (true, false), (false, true), (true, true)].flatMap fun k =>
      (tCuts U).flatMap fun c => (tCuts V).flatMap fun r =>
        [false, true].flatMap fun sp => [false, true].map fun a => TStep.zoom k c r sp a) ++
  (fr.flatMap fun f => (tCuts (Ls f.2)).flatMap fun c => (tCuts (Ws f.2)).flatMap fun r =>
      [false, true].map fun a => TStep.uturn f.1 f.2 c r a)

/-- Stable, endpoint-localizing candidate order for `tCan`:
Pass 1: centered aspect-safe sep (`[3L/8, 5L/8]`), smooth axis priority, Hilbert-aligned junction side;
Pass 2: centered quadrant zoom (`midROrd`), keeping 3/4 of the box untouched Hilbert bulk;
Pass 3–6: remaining aspect-safe sep, remaining zoom, thin sep, and U-turns. -/
def tCandsOrd (U V : ℕ) (s t : Cell) : List TStep :=
  let Ls (sw : Bool) := if sw then V else U
  let Ws (sw : Bool) := if sw then U else V
  let swOrder : List Bool :=
    if 3 * U > 4 * V then [false, true]
    else if 3 * V > 4 * U then [true, false]
    else if (s.2 - t.2) + (t.2 - s.2) > (s.1 - t.1) + (t.1 - s.1) then [true, false]
    else [false, true]
  let spOrder : List Bool := if V ≤ U then [false, true] else [true, false]
  let jOrder (sw : Bool) : List ℕ :=
    let W := Ws sw
    let pSum := if sw then s.1 + t.1 else s.2 + t.2
    if pSum < W then [W - 1, W - 2, 0, 1] else [0, 1, W - 1, W - 2]
  let corners : List (Bool × Bool) := [(false, false), (true, false), (false, true), (true, true)]
  let pass1 := swOrder.flatMap fun sw => (tCutsCenterGood (Ls sw) (Ws sw)).flatMap fun c =>
    (jOrder sw).map fun j => TStep.sep sw c j
  let pass2 := corners.flatMap fun k => (midROrd U).flatMap fun c => (midROrd V).flatMap fun r =>
    if ShapeOK ⟨0, 0, c, r⟩ then
      spOrder.flatMap fun sp => [false, true].map fun a => TStep.zoom k c r sp a
    else []
  let pass3 := swOrder.flatMap fun sw => (tCutsOtherGood (Ls sw) (Ws sw)).flatMap fun c =>
    (jOrder sw).map fun j => TStep.sep sw c j
  let pass4 := corners.flatMap fun k => (tCutsOrd U).flatMap fun c => (tCutsOrd V).flatMap fun r =>
    spOrder.flatMap fun sp => [false, true].map fun a => TStep.zoom k c r sp a
  let pass5 := swOrder.flatMap fun sw => (tCutsThin (Ls sw) (Ws sw)).flatMap fun c =>
    (jOrder sw).map fun j => TStep.sep sw c j
  let pass6 := swOrder.flatMap fun sw => corners.flatMap fun k =>
    (tCutsOrd (Ls sw)).flatMap fun c => (tCutsOrd (Ws sw)).flatMap fun r =>
      [false, true].map fun a => TStep.uturn k sw c r a
  pass1 ++ pass2 ++ pass3 ++ pass4 ++ pass5 ++ pass6

theorem mem_tCandsOrd {U V : ℕ} {s t : Cell} {st : TStep} (h : st ∈ tCands U V) :
    st ∈ tCandsOrd U V s t := by
  have hsw : ∀ b : Bool, b ∈ (if 3 * U > 4 * V then [false, true]
      else if 3 * V > 4 * U then [true, false]
      else if (s.2 - t.2) + (t.2 - s.2) > (s.1 - t.1) + (t.1 - s.1) then [true, false]
      else [false, true]) := by
    intro b; split_ifs <;> cases b <;> simp
  have hsp : ∀ b : Bool, b ∈ (if V ≤ U then [false, true] else [true, false]) := by
    intro b; split_ifs <;> cases b <;> simp
  have hj : ∀ (sw : Bool) (j : ℕ),
      j ∈ [0, 1, (if sw then U else V) - 1, (if sw then U else V) - 2] →
      j ∈ (if (if sw then s.1 + t.1 else s.2 + t.2) < (if sw then U else V)
        then [(if sw then U else V) - 1, (if sw then U else V) - 2, 0, 1]
        else [0, 1, (if sw then U else V) - 1, (if sw then U else V) - 2]) := by
    intro sw j hj'
    cases sw <;> simp only [↓reduceIte, Bool.false_eq_true, List.mem_cons, List.not_mem_nil, or_false] at hj' ⊢ <;>
      split_ifs <;> simp only [List.mem_cons, List.not_mem_nil, or_false] <;> tauto
  unfold tCands at h
  unfold tCandsOrd
  simp only [List.mem_append] at h ⊢
  rcases h with (hsep | hzoom) | huturn
  · simp only [List.mem_flatMap, List.mem_map] at hsep
    obtain ⟨sw, -, c, hc, j, hj', rfl⟩ := hsep
    rcases mem_tCuts_partition (W := if sw then U else V) hc with hc1 | hc2 | hc3
    · left; left; left; left; left
      simp only [List.mem_flatMap, List.mem_map]
      exact ⟨sw, hsw sw, c, hc1, j, hj sw j hj', rfl⟩
    · left; left; left; right
      simp only [List.mem_flatMap, List.mem_map]
      exact ⟨sw, hsw sw, c, hc2, j, hj sw j hj', rfl⟩
    · left; right
      simp only [List.mem_flatMap, List.mem_map]
      exact ⟨sw, hsw sw, c, hc3, j, hj sw j hj', rfl⟩
  · simp only [List.mem_flatMap, List.mem_map] at hzoom
    obtain ⟨k, hk, c, hc, r, hr, sp, -, a, ha, rfl⟩ := hzoom
    left; left; right
    simp only [List.mem_flatMap, List.mem_map]
    exact ⟨k, hk, c, mem_tCutsOrd.2 hc, r, mem_tCutsOrd.2 hr, sp, hsp sp, a, ha, rfl⟩
  · simp only [List.mem_flatMap, List.mem_map] at huturn
    obtain ⟨⟨k, sw⟩, hks, c, hc, r, hr, a, ha, rfl⟩ := huturn
    right
    simp only [List.mem_flatMap, List.mem_map]
    have hk : k ∈ [(false, false), (true, false), (false, true), (true, true)] := by
      obtain ⟨k1, k2⟩ := k; cases k1 <;> cases k2 <;> simp
    exact ⟨sw, hsw sw, k, hk, c, mem_tCutsOrd.2 hc, r, mem_tCutsOrd.2 hr, a, ha, rfl⟩

/-- A T job with the rules: the first candidate step that returns a path
(ends outside the box are rejected). -/
def tCan (U V : ℕ) (s t : Cell) : Option (List Cell) :=
  if (boxO U V).mem s ∧ (boxO U V).mem t then (tCandsOrd U V s t).findSome? (tRun (U + V + 1) U V s t)
  else none

end RunT

end StGilbert.Two
