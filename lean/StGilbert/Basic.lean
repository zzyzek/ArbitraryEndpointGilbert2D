/-
SPDX-License-Identifier: CC0-1.0
Dedicated to the public domain under CC0 1.0 Universal.
-/
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Linarith

/-!
# Cells, boxes, paths, covers

A cell is a pair `(x, y)` of naturals. A box is an axis-aligned rectangle of
cells. A job on a box is a list of endpoint pairs; a cover of the box for the
job is one path per pair, the paths together visiting every cell of the box
exactly once. A one-pair job is a Hamiltonian path problem; a two-pair job is
a k = 2 Zig-Zag Numberlink instance.

The gluing lemmas at the end are the only facts about cuts that the
construction needs: covers of the two sides of a cut, joined through
adjacent junction cells, give a cover of the box.
-/

namespace StGilbert

abbrev Cell := ℕ × ℕ

/-- Grid adjacency: the cells differ by one in exactly one coordinate. -/
def Adj (p q : Cell) : Prop :=
  (p.2 = q.2 ∧ (q.1 = p.1 + 1 ∨ p.1 = q.1 + 1)) ∨
  (p.1 = q.1 ∧ (q.2 = p.2 + 1 ∨ p.2 = q.2 + 1))

theorem Adj.symm {p q : Cell} (h : Adj p q) : Adj q p := by
  unfold Adj at *; omega

structure Box where
  x0 : ℕ
  y0 : ℕ
  w  : ℕ
  h  : ℕ
deriving DecidableEq, Repr

def Box.mem (B : Box) (p : Cell) : Prop :=
  B.x0 ≤ p.1 ∧ p.1 < B.x0 + B.w ∧ B.y0 ≤ p.2 ∧ p.2 < B.y0 + B.h

instance (B : Box) (p : Cell) : Decidable (B.mem p) := by
  unfold Box.mem; infer_instance

def Box.area (B : Box) : ℕ := B.w * B.h

/-- `P` is a path from `a` to `b`: it starts at `a`, ends at `b`, and
consecutive cells are adjacent. -/
def IsPathFT (P : List Cell) (a b : Cell) : Prop :=
  P.head? = some a ∧ P.getLast? = some b ∧ P.IsChain Adj

/-- `Cover B J S`: path `i` of `S` runs between the endpoints of pair `i` of
`J`, and the paths together visit every cell of `B` exactly once. -/
def Cover (B : Box) (J : List (Cell × Cell)) (S : List (List Cell)) : Prop :=
  List.Forall₂ (fun e P => IsPathFT P e.1 e.2) J S ∧ S.flatten.Nodup ∧
    ∀ p, p ∈ S.flatten ↔ B.mem p

/-! ## Cuts -/

/-- The part of `B` left of a vertical cut after `c` columns. -/
def Box.lox (B : Box) (c : ℕ) : Box := ⟨B.x0, B.y0, c, B.h⟩
/-- The part of `B` right of a vertical cut after `c` columns. -/
def Box.hix (B : Box) (c : ℕ) : Box := ⟨B.x0 + c, B.y0, B.w - c, B.h⟩
/-- The part of `B` below a horizontal cut after `c` rows. -/
def Box.loy (B : Box) (c : ℕ) : Box := ⟨B.x0, B.y0, B.w, c⟩
/-- The part of `B` above a horizontal cut after `c` rows. -/
def Box.hiy (B : Box) (c : ℕ) : Box := ⟨B.x0, B.y0 + c, B.w, B.h - c⟩

/-- The two sides of a cut, as a pair `(lo, hi)`. Axis `false` is a vertical
cut (splitting x), axis `true` a horizontal cut (splitting y). -/
def Box.cut (B : Box) (ax : Bool) (c : ℕ) : Box × Box :=
  if ax then (B.loy c, B.hiy c) else (B.lox c, B.hix c)

theorem Box.cut_mem {B : Box} {ax : Bool} {c : ℕ} (hc : c ≤ (if ax then B.h else B.w))
    (p : Cell) : B.mem p ↔ (B.cut ax c).1.mem p ∨ (B.cut ax c).2.mem p := by
  cases ax <;> simp [Box.cut, Box.lox, Box.hix, Box.loy, Box.hiy, Box.mem] at * <;> omega

theorem Box.cut_disj (B : Box) (ax : Bool) (c : ℕ) (p : Cell) :
    (B.cut ax c).1.mem p → ¬ (B.cut ax c).2.mem p := by
  cases ax <;> simp [Box.cut, Box.lox, Box.hix, Box.loy, Box.hiy, Box.mem] <;> omega

/-! ## Gluing -/

theorem IsPathFT.append {P Q : List Cell} {a u v b : Cell} (hP : IsPathFT P a u)
    (hQ : IsPathFT Q v b) (huv : Adj u v) : IsPathFT (P ++ Q) a b := by
  obtain ⟨hPh, hPl, hPc⟩ := hP
  obtain ⟨hQh, hQl, hQc⟩ := hQ
  have hPne : P ≠ [] := by rintro rfl; simp at hPh
  have hQne : Q ≠ [] := by rintro rfl; simp at hQh
  refine ⟨?_, ?_, ?_⟩
  · rw [List.head?_append_of_ne_nil _ hPne]; exact hPh
  · rw [List.getLast?_append_of_ne_nil _ hQne]; exact hQl
  · refine hPc.append hQc ?_
    intro x hx y hy
    rw [hPl] at hx; rw [hQh] at hy
    simp at hx hy; subst hx; subst hy; exact huv

/-- A cover of `B` from covers of the two sides of a partition, when the
parent paths are a rearrangement of the child paths' cells (the routing is
checked separately, path by path). -/
theorem Cover.glue {B lo hi : Box} {J Jlo Jhi : List (Cell × Cell)}
    {S Slo Shi : List (List Cell)}
    (hlo : Cover lo Jlo Slo) (hhi : Cover hi Jhi Shi)
    (hpart : ∀ p, B.mem p ↔ lo.mem p ∨ hi.mem p)
    (hdisj : ∀ p, lo.mem p → ¬ hi.mem p)
    (hperm : S.flatten.Perm (Slo.flatten ++ Shi.flatten))
    (hpaths : List.Forall₂ (fun e P => IsPathFT P e.1 e.2) J S) : Cover B J S := by
  refine ⟨hpaths, ?_, ?_⟩
  · refine hperm.nodup_iff.2 (List.nodup_append.2 ⟨hlo.2.1, hhi.2.1, ?_⟩)
    intro p hp q hq hpq
    subst hpq
    exact hdisj p ((hlo.2.2 p).1 hp) ((hhi.2.2 p).1 hq)
  · intro p
    rw [hperm.mem_iff, List.mem_append, hlo.2.2 p, hhi.2.2 p, hpart p]

end StGilbert
