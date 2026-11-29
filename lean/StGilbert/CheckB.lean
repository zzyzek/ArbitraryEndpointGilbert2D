/-
SPDX-License-Identifier: CC0-1.0
Dedicated to the public domain under CC0 1.0 Universal.
-/
import StGilbert.Check
import Mathlib.Order.Interval.Finset.Nat

/-!
# A Boolean cover check on any box

`coverB B J S` checks that path `i` of `S` runs between the ends of pair `i`
of `J` through adjacent cells, and that the paths together visit every cell
of `B` exactly once. `coverB_sound` turns a passing check into `Cover B J S`.
The general construction checks its stored leaf paths with it at run time.
-/

namespace StGilbert

/-- Index of a cell of `B` in a bitmask. -/
def idxB (B : Box) (p : Cell) : ℕ := (p.2 - B.y0) * B.w + (p.1 - B.x0)

/-- Walk the cells, keeping a bitmask of visited indices. `none` if a cell
lies outside `B` or was visited before. -/
def walkB (B : Box) : ℕ → List Cell → Option ℕ
  | mask, [] => some mask
  | mask, p :: ps =>
    if B.mem p ∧ mask.testBit (idxB B p) = false then
      walkB B (mask ||| (1 <<< idxB B p)) ps
    else none

theorem walkB_sound {B : Box} :
    ∀ {L : List Cell} {mask mask' : ℕ}, walkB B mask L = some mask' →
      L.Nodup ∧ (∀ p ∈ L, B.mem p ∧ mask.testBit (idxB B p) = false)
  | [], mask, mask', hw => by simp
  | p :: ps, mask, mask', hw => by
    simp only [walkB] at hw
    split_ifs at hw with hc
    obtain ⟨hnd, hin⟩ := walkB_sound hw
    have hbit : ∀ i, (mask ||| (1 <<< idxB B p)).testBit i =
        (mask.testBit i || decide (idxB B p = i)) := by
      intro i; rw [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]
    refine ⟨List.nodup_cons.2 ⟨?_, hnd⟩, ?_⟩
    · intro hp
      have := (hin p hp).2
      rw [hbit] at this
      simp at this
    · intro q hq
      rcases List.mem_cons.1 hq with rfl | hq
      · exact hc
      · have := (hin q hq).2
        rw [hbit] at this
        simp only [Bool.or_eq_false_iff] at this
        exact ⟨(hin q hq).1, this.1⟩

/-- A duplicate-free list of `w * h` cells of `B` contains every cell of `B`. -/
theorem mem_of_cardB {B : Box} {L : List Cell} (hnd : L.Nodup) (hin : ∀ p ∈ L, B.mem p)
    (hlen : L.length = B.w * B.h) : ∀ p, B.mem p → p ∈ L := by
  classical
  have hsub : L.toFinset ⊆ Finset.Ico B.x0 (B.x0 + B.w) ×ˢ Finset.Ico B.y0 (B.y0 + B.h) := by
    intro p hp
    have := hin p (List.mem_toFinset.1 hp)
    unfold Box.mem at this
    simp only [Finset.mem_product, Finset.mem_Ico]
    omega
  have hcard : (Finset.Ico B.x0 (B.x0 + B.w) ×ˢ Finset.Ico B.y0 (B.y0 + B.h)).card ≤
      L.toFinset.card := by
    rw [List.toFinset_card_of_nodup hnd, hlen, Finset.card_product, Nat.card_Ico, Nat.card_Ico,
      Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  intro p hp
  have : p ∈ Finset.Ico B.x0 (B.x0 + B.w) ×ˢ Finset.Ico B.y0 (B.y0 + B.h) := by
    unfold Box.mem at hp
    simp only [Finset.mem_product, Finset.mem_Ico]
    omega
  rw [← heq] at this
  exact List.mem_toFinset.1 this

/-- `P` runs from `a` to `b` through adjacent cells. -/
def pathB (P : List Cell) (a b : Cell) : Bool :=
  (P.head? == some a) && (P.getLast? == some b) && chainB P

theorem pathB_sound {P : List Cell} {a b : Cell} (h : pathB P a b = true) : IsPathFT P a b := by
  simp only [pathB, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1, h.1.2, chainB_sound h.2⟩

def pathsB : List (Cell × Cell) → List (List Cell) → Bool
  | [], [] => true
  | e :: J, P :: S => pathB P e.1 e.2 && pathsB J S
  | _, _ => false

theorem pathsB_sound : ∀ {J : List (Cell × Cell)} {S : List (List Cell)}, pathsB J S = true →
    List.Forall₂ (fun e P => IsPathFT P e.1 e.2) J S
  | [], [], _ => List.Forall₂.nil
  | _ :: _, _ :: _, h => by
    simp only [pathsB, Bool.and_eq_true] at h
    exact List.Forall₂.cons (pathB_sound h.1) (pathsB_sound h.2)
  | [], _ :: _, h => by simp [pathsB] at h
  | _ :: _, [], h => by simp [pathsB] at h

/-- Boolean cover check. -/
def coverB (B : Box) (J : List (Cell × Cell)) (S : List (List Cell)) : Bool :=
  pathsB J S && (S.flatten.length == B.w * B.h) && (walkB B 0 S.flatten).isSome

theorem coverB_sound {B : Box} {J : List (Cell × Cell)} {S : List (List Cell)}
    (h : coverB B J S = true) : Cover B J S := by
  simp only [coverB, Bool.and_eq_true, beq_iff_eq, Option.isSome_iff_exists] at h
  obtain ⟨⟨hp, hlen⟩, mask, hw⟩ := h
  obtain ⟨hnd, hin⟩ := walkB_sound hw
  exact ⟨pathsB_sound hp, hnd, fun p =>
    ⟨fun hm => (hin p hm).1, fun hm => mem_of_cardB hnd (fun q hq => (hin q hq).1) hlen p hm⟩⟩

end StGilbert

namespace StGilbert

/-! ## Completeness of the check -/

theorem idxB_inj {B : Box} {p q : Cell} (hp : B.mem p) (hq : B.mem q) (h : idxB B p = idxB B q) :
    p = q := by
  unfold idxB at h
  unfold Box.mem at hp hq
  have hw : 0 < B.w := by omega
  have h1 : (p.1 - B.x0) = (q.1 - B.x0) := by
    have := congrArg (· % B.w) h
    simp only [Nat.add_comm _ (p.1 - B.x0), Nat.add_comm _ (q.1 - B.x0), Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt (by omega : p.1 - B.x0 < B.w), Nat.mod_eq_of_lt (by omega : q.1 - B.x0 < B.w)] at this
    exact this
  have h2 : (p.2 - B.y0) = (q.2 - B.y0) := by
    rw [h1] at h
    have := Nat.add_right_cancel h
    exact Nat.eq_of_mul_eq_mul_right hw this
  exact Prod.ext (by omega) (by omega)

theorem walkB_complete {B : Box} :
    ∀ {L : List Cell} {mask : ℕ}, L.Nodup → (∀ p ∈ L, B.mem p) →
      (∀ p ∈ L, mask.testBit (idxB B p) = false) → (walkB B mask L).isSome
  | [], _, _, _, _ => rfl
  | p :: ps, mask, hnd, hin, hfree => by
    simp only [walkB]
    have hp := hin p (by simp)
    have hfp := hfree p (by simp)
    rw [ite_eq_left ⟨hp, hfp⟩]
    obtain ⟨hpn, hnd'⟩ := List.nodup_cons.1 hnd
    refine walkB_complete hnd' (fun q hq => hin q (by simp [hq])) (fun q hq => ?_)
    rw [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow, hfree q (by simp [hq]),
      Bool.false_or, decide_eq_false_iff_not]
    intro he
    exact hpn (idxB_inj hp (hin q (by simp [hq])) he ▸ hq)

theorem chainB_complete : ∀ {L : List Cell}, L.IsChain Adj → chainB L = true
  | [], _ => rfl
  | [_], _ => rfl
  | p :: q :: l, h => by
    obtain ⟨hpq, h'⟩ := List.isChain_cons_cons.1 h
    simp only [chainB, Bool.and_eq_true]
    refine ⟨?_, chainB_complete h'⟩
    unfold Adj at hpq
    simp only [adjB, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
    omega

theorem pathsB_complete : ∀ {J : List (Cell × Cell)} {S : List (List Cell)},
    List.Forall₂ (fun e P => IsPathFT P e.1 e.2) J S → pathsB J S = true
  | [], [], _ => rfl
  | _ :: _, _ :: _, List.Forall₂.cons h1 h2 => by
    simp only [pathsB, Bool.and_eq_true]
    refine ⟨?_, pathsB_complete h2⟩
    obtain ⟨hh, hl, hc⟩ := h1
    simp only [pathB, Bool.and_eq_true, beq_iff_eq]
    exact ⟨⟨hh, hl⟩, chainB_complete hc⟩

/-- The check is exact: every cover passes it. -/
theorem coverB_complete {B : Box} {J : List (Cell × Cell)} {S : List (List Cell)}
    (h : Cover B J S) : coverB B J S = true := by
  classical
  obtain ⟨h1, h2, h3⟩ := h
  have hin : ∀ p ∈ S.flatten, B.mem p := fun p hp => (h3 p).1 hp
  have hlen : S.flatten.length = B.w * B.h := by
    have hfs : S.flatten.toFinset = Finset.Ico B.x0 (B.x0 + B.w) ×ˢ Finset.Ico B.y0 (B.y0 + B.h) := by
      ext p
      simp only [List.mem_toFinset, h3, Box.mem, Finset.mem_product, Finset.mem_Ico]
      omega
    rw [← List.toFinset_card_of_nodup h2, hfs, Finset.card_product, Nat.card_Ico, Nat.card_Ico,
      Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
  simp only [coverB, Bool.and_eq_true, beq_iff_eq]
  exact ⟨⟨pathsB_complete h1, hlen⟩, walkB_complete h2 hin (fun p _ => Nat.zero_testBit _)⟩

end StGilbert
