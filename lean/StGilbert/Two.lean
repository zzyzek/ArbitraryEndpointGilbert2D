/-
SPDX-License-Identifier: CC0-1.0
Dedicated to the public domain under CC0 1.0 Universal.
-/
import StGilbert.OneMain
import StGilbert.TwoLeafData

/-!
# Both ends interior: two-path jobs (W)

A W job is given in its canonical frame: the box `U × V` at the origin, even
area, ends `s`, `t`, port `pa` one of `(U-1, 0)`, `(U-1, 1)` (right side,
next to the bottom-right corner) and port `pb` one of `(0, V-1)` and
`wB1 lp V` (next to the top-left corner): `(1, V-1)` on the top side for
layout O (`lp = false`), `(0, V-2)` on the left side for layout P
(`lp = true`). A result `(P1, P2, f)` (`ZRes`) is a cover by two paths:
`P1` from `s` to `pb` (`f`) or `pa`, `P2` from the other port to `t`
(end pairs `zJ f s t pa pb`).

Rules (cuts in the middle third, nearest the middle first; the first valid
candidate is taken; validity uses only the geometry and the colours of the
ends):

* sepx / sepy: a cut with `s`, `t` on different sides; one-interior jobs
  (`onePath`) from each port to the end on its side.
* peelx / peely: a cut with both ends on one side; a corner job (`cGo`) on
  the other side from its port to a junction next to a new port of the ends'
  part, and a W job on the ends' part, moved to its canonical frame
  (translation, transpose or half turn).

Boxes with short side at most 9 first look the job up in a table of stored
covers (leaves and exceptions); leaf boxes use only the table.
Reference: `provable/tw4_rule.js` (CANON NOWZOOM NOS) and
`provable/witness_w.js`.
-/

namespace StGilbert.Two

/-! ## Cuts and ports -/

/-- Cut positions in the middle third of a side of length `L`, nearest the
middle first (`m, m+1, m-1, m+2, …` with `m = L / 2`). -/
def cutsM (L : ℕ) : List ℕ :=
  ((List.range (L + 1)).flatMap fun d => [L / 2 - d, L / 2 + d + 1]).filter fun c =>
    decide (4 ≤ c ∧ c + 4 ≤ L ∧ L ≤ 3 * c ∧ 3 * c ≤ 2 * L)

/-- Second candidate cell of port B: on the top side (O) or the left side (P). -/
def wB1 (lp : Bool) (V : ℕ) : Cell := if lp then (0, V - 2) else (1, V - 1)

/-- `c` is a corner cell between `s` and `t`. -/
def trapAt (c s t : Cell) : Prop := Adj s c ∧ Adj t c

instance (c s t : Cell) : Decidable (trapAt c s t) := by unfold trapAt Adj; infer_instance

/-- A corner of `U × V` is between the ends. -/
def wTrap (U V : ℕ) (s t : Cell) : Prop :=
  trapAt (0, 0) s t ∨ trapAt (U - 1, 0) s t ∨ trapAt (0, V - 1) s t ∨ trapAt (U - 1, V - 1) s t

instance (U V : ℕ) (s t : Cell) : Decidable (wTrap U V s t) := by unfold wTrap; infer_instance

/-- The infeasible small W jobs: layout O on `4 × 4` with both ends among
`(1,0)`, `(0,1)`, `(2,1)`, `(1,2)`. -/
def wInf (lp : Bool) (U V : ℕ) (s t : Cell) : Prop :=
  lp = false ∧ U = 4 ∧ V = 4 ∧
  (s = (1, 0) ∨ s = (0, 1) ∨ s = (2, 1) ∨ s = (1, 2)) ∧
  (t = (1, 0) ∨ t = (0, 1) ∨ t = (2, 1) ∨ t = (1, 2))

instance (lp : Bool) (U V : ℕ) (s t : Cell) : Decidable (wInf lp U V s t) := by
  unfold wInf; infer_instance

/-- The invariant of a canonical W job (geometry only). -/
def InvW (lp : Bool) (U V : ℕ) (s t : Cell) : Prop :=
  ShapeOK (boxO U V) ∧ evenB (boxO U V) ∧ (boxO U V).mem s ∧ (boxO U V).mem t ∧ s ≠ t ∧
  s ≠ (U - 1, 0) ∧ s ≠ (U - 1, 1) ∧ s ≠ (0, V - 1) ∧ s ≠ wB1 lp V ∧
  t ≠ (U - 1, 0) ∧ t ≠ (U - 1, 1) ∧ t ≠ (0, V - 1) ∧ t ≠ wB1 lp V ∧
  ¬ wTrap U V s t ∧ ¬ wInf lp U V s t

instance (lp : Bool) (U V : ℕ) (s t : Cell) : Decidable (InvW lp U V s t) := by
  unfold InvW; infer_instance

/-! ## Steps -/

inductive WStep
  | sepx (c : ℕ)
  | sepy (r : ℕ)
  | peelx (c : ℕ)
  | peely (r : ℕ)
  deriving Repr, DecidableEq

/-- The end left of (below) the cut, and the other end. -/
def loEnd (lo : Bool) (s t : Cell) : Cell := if lo then s else t

/-- Validity of a W step on `U × V` (geometry and the colours of the ends).
For a sep, each part is even or its end has the colour of its corner cell
(odd parts), so that ports of suitable colours exist. For a peel, the ends'
part with its new port satisfies `InvW` once moved to its frame; the
conditions are stated in the parent's coordinates. -/
def wValid (lp : Bool) (U V : ℕ) (s t : Cell) : WStep → Prop
  | .sepx c => (s.1 < c ↔ c ≤ t.1) ∧ ShapeOK ⟨0, 0, c, V⟩ ∧ ShapeOK ⟨c, 0, U - c, V⟩ ∧
      (evenB ⟨0, 0, c, V⟩ ∨ col (loEnd (decide (s.1 < c)) s t) = 0) ∧
      (evenB ⟨c, 0, U - c, V⟩ ∨ col (loEnd (decide (s.1 < c)) t s) = c % 2)
  | .sepy r => (s.2 < r ↔ r ≤ t.2) ∧ ShapeOK ⟨0, 0, U, r⟩ ∧ ShapeOK ⟨0, r, U, V - r⟩ ∧
      (evenB ⟨0, 0, U, r⟩ ∨ col (loEnd (decide (s.2 < r)) s t) = 0) ∧
      (evenB ⟨0, r, U, V - r⟩ ∨ col (loEnd (decide (s.2 < r)) t s) = r % 2)
  | .peelx c => (c ≤ s.1 ↔ c ≤ t.1) ∧ ShapeOK ⟨0, 0, c, V⟩ ∧ ShapeOK ⟨c, 0, U - c, V⟩ ∧
      evenB ⟨0, 0, c, V⟩ ∧ evenB ⟨c, 0, U - c, V⟩ ∧
      (if c ≤ s.1 then
        s ≠ (c, V - 1) ∧ s ≠ (c, V - 2) ∧ t ≠ (c, V - 1) ∧ t ≠ (c, V - 2) ∧
        ¬ trapAt (c, 0) s t
      else
        s ≠ (c - 1, 0) ∧ s ≠ (c - 1, 1) ∧ t ≠ (c - 1, 0) ∧ t ≠ (c - 1, 1) ∧
        ¬ trapAt (c - 1, V - 1) s t ∧ ¬ wInf lp c V s t)
  | .peely r => (r ≤ s.2 ↔ r ≤ t.2) ∧ ShapeOK ⟨0, 0, U, r⟩ ∧ ShapeOK ⟨0, r, U, V - r⟩ ∧
      evenB ⟨0, 0, U, r⟩ ∧ evenB ⟨0, r, U, V - r⟩ ∧
      (if r ≤ s.2 then
        s ≠ (U - 1, r) ∧ s ≠ (U - 2, r) ∧ t ≠ (U - 1, r) ∧ t ≠ (U - 2, r) ∧
        ¬ trapAt (0, r) s t ∧
        (lp = true → ¬ wInf false U (V - r) (U - 1 - s.1, V - 1 - s.2) (U - 1 - t.1, V - 1 - t.2))
      else
        s ≠ (0, r - 1) ∧ s ≠ (1, r - 1) ∧ t ≠ (0, r - 1) ∧ t ≠ (1, r - 1) ∧
        ¬ trapAt (U - 1, r - 1) s t ∧ ¬ wInf false U r s t)

instance (lp : Bool) (U V : ℕ) (s t : Cell) (w : WStep) : Decidable (wValid lp U V s t w) := by
  cases w <;> unfold wValid <;> infer_instance

/-- Candidates in the order of the reference: sep in x, sep in y, peel in
x, peel in y, each over `cutsM`. -/
def wCands (U V : ℕ) : List WStep :=
  (cutsM U).map WStep.sepx ++ (cutsM V).map WStep.sepy ++
  (cutsM U).map WStep.peelx ++ (cutsM V).map WStep.peely

def wYFirst (U V : ℕ) (s t : Cell) : Bool :=
  decide (3 * V > 4 * U ∨ (3 * U ≤ 4 * V ∧ (s.2 - t.2) + (t.2 - s.2) > (s.1 - t.1) + (t.1 - s.1)))

/-- Stable axis-ordered candidates for `wPlan`. -/
def wCandsOrd (U V : ℕ) (s t : Cell) : List WStep :=
  if wYFirst U V s t then
    (cutsM V).map WStep.sepy ++ (cutsM U).map WStep.sepx ++
    (cutsM V).map WStep.peely ++ (cutsM U).map WStep.peelx
  else wCands U V

theorem mem_wCandsOrd {U V : ℕ} {s t : Cell} {w : WStep} :
    w ∈ wCandsOrd U V s t ↔ w ∈ wCands U V := by
  unfold wCandsOrd wCands
  split_ifs
  · simp only [List.mem_append]; tauto
  · rfl

def wPlan (lp : Bool) (U V : ℕ) (s t : Cell) : Option WStep :=
  (wCandsOrd U V s t).find? fun w => decide (wValid lp U V s t w)

/-! ## The table -/

/-- Small boxes: short side at most 9, long side at most 27 (the shapes of
the table). -/
def wSmall (U V : ℕ) : Prop := min U V ≤ 9 ∧ max U V ≤ 27

instance (U V : ℕ) : Decidable (wSmall U V) := by unfold wSmall; infer_instance

/-- The stored row of the job with ends `a`, `b` (in this order), if any. -/
def wRow (lp : Bool) (U V : ℕ) (a b : Cell) : Option (ℕ × ℕ × Bool × ℕ × ℕ × ℕ) :=
  (TwoLeafData.tabW.lookup ((if lp then 4096 else 0) + U * 64 + V)).bind fun rows =>
    rows.lookup (key5 a b)

/-- `z` if it passes `coverB` as a cover of the canonical W job. -/
def wChk (U V : ℕ) (a b pa pb : Cell) (z : ZRes) : Option ZRes :=
  if coverB (boxO U V) (zJ z.2.2 a b pa pb) [z.1, z.2.1] then some z else none

/-- The cover stored in row value `e` (`bitA, bitB, flag, n1, m1, m2`) for
the job with ends `a`, `b` and the given ports, checked by `coverB`. -/
def wTabE (U V : ℕ) (a b pa pb : Cell) (e : ℕ × ℕ × Bool × ℕ × ℕ × ℕ) : Option ZRes :=
  wChk U V a b pa pb (decode e.2.2.2.1 a e.2.2.2.2.1,
    decode (U * V - e.2.2.2.1 - 2) (if e.2.2.1 then pa else pb) e.2.2.2.2.2, e.2.2.1)

/-- The stored cover of the job with ends `a`, `b`, checked by `coverB`
against the given ports (a row stores the colour offsets `bitA`, `bitB` of
the ports it was made for; other ports fail the check). -/
def wTab1 (lp : Bool) (U V : ℕ) (a b pa pb : Cell) : Option ZRes :=
  (wRow lp U V a b).bind (wTabE U V a b pa pb)

/-- Table lookup: rows are keyed by the ends in the order of `key5` (smaller
key first); with the ends the other way round both paths are reversed. -/
def wTabT (lp : Bool) (U V : ℕ) (s t pa pb : Cell) : Option ZRes :=
  if key5 t s < key5 s t then
    (wTab1 lp U V t s pa pb).map fun z => (z.2.1.reverse, z.1.reverse, !z.2.2)
  else wTab1 lp U V s t pa pb

/-- The ends are in the box and the ports are port cells. -/
def wGuard (lp : Bool) (U V : ℕ) (s t pa pb : Cell) : Prop :=
  (boxO U V).mem s ∧ (boxO U V).mem t ∧ (pa = (U - 1, 0) ∨ pa = (U - 1, 1)) ∧
  (pb = (0, V - 1) ∨ pb = wB1 lp V)

instance (lp : Bool) (U V : ℕ) (s t pa pb : Cell) : Decidable (wGuard lp U V s t pa pb) := by
  unfold wGuard; infer_instance

/-! ## Running a step -/

section RunW
variable (goW : Bool → ℕ → ℕ → Cell → Cell → Cell → Cell → Option ZRes)

/-- The one-interior job from port `p` to end `e` on box `B`, as a path from
`e` to `p` (`toP`) or from `p` to `e`. -/
def oneJob (B : Box) (p e : Cell) (toP : Bool) : Option (List Cell) :=
  if Compat B p e then (onePath B p e).map fun P => if toP then P.reverse else P else none

/-- Map the paths of a child W job's result back to the parent along `g`. -/
def wBack (g : Cell → Cell) (z : ZRes) : ZRes := (z.1.map g, z.2.1.map g, z.2.2)

/-- Run a W step. In each peel, `np` is the new port, `jc` the junction
next to it on the removed part, `PR` the corner job from the removed port to
`jc`; the child's result is glued to `PR` at `np`. -/
def wRun (lp : Bool) (U V : ℕ) (s t pa pb : Cell) : WStep → Option ZRes
  | .sepx c =>
      if s.1 < c then
        (oneJob ⟨0, 0, c, V⟩ pb s true).bind fun P1 =>
          (oneJob ⟨c, 0, U - c, V⟩ pa t false).map fun P2 => (P1, P2, true)
      else
        (oneJob ⟨c, 0, U - c, V⟩ pa s true).bind fun P1 =>
          (oneJob ⟨0, 0, c, V⟩ pb t false).map fun P2 => (P1, P2, false)
  | .sepy r =>
      if s.2 < r then
        (oneJob ⟨0, 0, U, r⟩ pa s true).bind fun P1 =>
          (oneJob ⟨0, r, U, V - r⟩ pb t false).map fun P2 => (P1, P2, false)
      else
        (oneJob ⟨0, r, U, V - r⟩ pb s true).bind fun P1 =>
          (oneJob ⟨0, 0, U, r⟩ pa t false).map fun P2 => (P1, P2, true)
  | .peelx c =>
      if c ≤ s.1 then
        -- ends right: corner job on the left part from pb; child P on the right part
        let np := pickC (c, V - 1) (c, V - 2) (col pb)
        let jc : Cell := (c - 1, np.2)
        (cGo ⟨0, 0, c, V⟩ pb jc).bind fun PR =>
          (goW true (U - c) V (s.1 - c, s.2) (t.1 - c, t.2) (U - c - 1, pa.2) (0, np.2)).map
            fun z =>
              let z' := wBack (tr (c, 0)) z
              if z'.2.2 then (z'.1 ++ PR.reverse, z'.2.1, true) else (z'.1, PR ++ z'.2.1, false)
      else
        -- ends left: corner job on the right part from pa; child on the left part
        let np := pickC (c - 1, 0) (c - 1, 1) (col pa)
        let jc : Cell := (c, np.2)
        (cGo ⟨c, 0, U - c, V⟩ pa jc).bind fun PR =>
          (goW lp c V s t np pb).map fun z =>
            if z.2.2 then (z.1, PR ++ z.2.1, true) else (z.1 ++ PR.reverse, z.2.1, false)
  | .peely r =>
      if r ≤ s.2 then
        -- ends top: corner job on the bottom part from pa; child on the top part
        let np := pickC (U - 1, r) (U - 2, r) (col pa)
        let jc : Cell := (np.1, r - 1)
        (cGo ⟨0, 0, U, r⟩ pa jc).bind fun PR =>
          let Q : Box := ⟨0, r, U, V - r⟩
          let k : Bool × Bool := (lp, lp)
          let sw : Bool := !lp
          (goW (!lp) (fU Q sw) (fV Q sw) (ffr Q k sw s) (ffr Q k sw t) (ffr Q k sw pb)
              (ffr Q k sw np)).map fun z =>
            let z' := wBack (fto Q k sw) z
            if z'.2.2 then (z'.1 ++ PR.reverse, z'.2.1, false) else (z'.1, PR ++ z'.2.1, true)
      else
        -- ends bottom: corner job on the top part from pb; child O on the bottom part
        let np := pickC (0, r - 1) (1, r - 1) (col pb)
        let jc : Cell := (np.1, r)
        (cGo ⟨0, r, U, V - r⟩ pb jc).bind fun PR =>
          (goW false U r s t pa np).map fun z =>
            if z.2.2 then (z.1 ++ PR.reverse, z.2.1, true) else (z.1, PR ++ z.2.1, false)

/-- One canonical W step: the table for small boxes, the rules otherwise.
Jobs whose ends are outside the box or whose ports are not port cells are
rejected. -/
def wCan (lp : Bool) (U V : ℕ) (s t pa pb : Cell) : Option ZRes :=
  if ¬ wGuard lp U V s t pa pb then none else
  match (if wSmall U V then wTabT lp U V s t pa pb else none) with
  | some z => some z
  | none =>
    if zLeaf U V then none
    else match wPlan lp U V s t with
      | some w => wRun goW lp U V s t pa pb w
      | none => none

end RunW

/-- W jobs with fuel `n`. -/
def wGo : ℕ → Bool → ℕ → ℕ → Cell → Cell → Cell → Cell → Option ZRes
  | 0, _, _, _, _, _, _, _ => none
  | n + 1, lp, U, V, s, t, pa, pb => wCan (wGo n) lp U V s t pa pb

end StGilbert.Two
