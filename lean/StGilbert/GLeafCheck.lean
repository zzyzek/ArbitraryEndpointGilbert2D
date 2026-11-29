/-
SPDX-License-Identifier: CC0-1.0
Dedicated to the public domain under CC0 1.0 Universal.
-/
import StGilbert.General
import Mathlib.Tactic.IntervalCases

/-!
# Completeness of the one-path leaf table

For each one-path leaf shape `w × h` (`h ≤ w`, and `w ≤ 7` or `w ≤ 9`,
`h ≤ 7`) the kernel checks (one theorem per shape) that

* every stored entry, with its ends read back from the key, passes `coverB`;
* the stored keys are exactly the keys of the pairs of distinct
  colour-compatible cells, first cell first in row-major order (the rows
  are stored in key order, so this is a list equality).

`leafRel_cover` turns this into a cover for every leaf job.
-/

namespace StGilbert

/-- The cells of the `w × h` box at the origin, row by row. -/
def cellsOf (w h : ℕ) : List Cell := (List.range h).flatMap fun y => (List.range w).map fun x => (x, y)

theorem mem_cellsOf {w h : ℕ} {p : Cell} (hx : p.1 < w) (hy : p.2 < h) : p ∈ cellsOf w h := by
  simp only [cellsOf, List.mem_flatMap, List.mem_range, List.mem_map]
  exact ⟨p.2, hy, p.1, hx, rfl⟩

/-- The ends stored in a key (inverse of `key5` for coordinates below 32). -/
def keyA (k : ℕ) : Cell := (k / 32768, k / 1024 % 32)
def keyB (k : ℕ) : Cell := (k / 32 % 32, k % 32)

theorem key5_inv {a b : Cell} (ha2 : a.2 < 32) (hb1 : b.1 < 32) (hb2 : b.2 < 32) :
    keyA (key5 a b) = a ∧ keyB (key5 a b) = b := by
  unfold keyA keyB key5
  refine ⟨Prod.ext ?_ ?_, Prod.ext ?_ ?_⟩ <;> dsimp only <;> omega

/-- Keys required on the `w × h` box, in increasing order: pairs of distinct
compatible cells, first cell first in row-major order. -/
def reqKeys (w h : ℕ) : List ℕ :=
  (List.range w).flatMap fun a1 => (List.range h).flatMap fun a2 =>
    (List.range w).flatMap fun b1 => (List.range h).filterMap fun b2 =>
      if a2 * w + a1 < b2 * w + b1 ∧ Compat ⟨0, 0, w, h⟩ (a1, a2) (b1, b2) then
        some (key5 (a1, a2) (b1, b2))
      else none

/-- Every stored entry of the shape is valid and every required key is
stored. -/
def gLeafShape (w h : ℕ) : Bool :=
  match GLeafData.tabG.lookup (w * 32 + h) with
  | none => false
  | some rows =>
    (rows.all fun e => coverB ⟨0, 0, w, h⟩ [(keyA e.1, keyB e.1)] [decode (w * h - 1) (keyA e.1) e.2]) &&
      (rows.map Prod.fst == reqKeys w h)

theorem gleaf_4_4 : gLeafShape 4 4 = true := by decide +kernel
theorem gleaf_5_4 : gLeafShape 5 4 = true := by decide +kernel
theorem gleaf_5_5 : gLeafShape 5 5 = true := by decide +kernel
theorem gleaf_6_4 : gLeafShape 6 4 = true := by decide +kernel
theorem gleaf_6_5 : gLeafShape 6 5 = true := by decide +kernel
theorem gleaf_6_6 : gLeafShape 6 6 = true := by decide +kernel
theorem gleaf_7_4 : gLeafShape 7 4 = true := by decide +kernel
theorem gleaf_7_5 : gLeafShape 7 5 = true := by decide +kernel
theorem gleaf_7_6 : gLeafShape 7 6 = true := by decide +kernel
theorem gleaf_7_7 : gLeafShape 7 7 = true := by decide +kernel
theorem gleaf_8_4 : gLeafShape 8 4 = true := by decide +kernel
theorem gleaf_8_5 : gLeafShape 8 5 = true := by decide +kernel
theorem gleaf_8_6 : gLeafShape 8 6 = true := by decide +kernel
theorem gleaf_8_7 : gLeafShape 8 7 = true := by decide +kernel
theorem gleaf_9_4 : gLeafShape 9 4 = true := by decide +kernel
theorem gleaf_9_5 : gLeafShape 9 5 = true := by decide +kernel
theorem gleaf_9_6 : gLeafShape 9 6 = true := by decide +kernel
theorem gleaf_9_7 : gLeafShape 9 7 = true := by decide +kernel

theorem gLeafShape_ok {w h : ℕ} (h4 : 4 ≤ h) (hhw : h ≤ w) (hl : w ≤ 7 ∨ (w ≤ 9 ∧ h ≤ 7)) :
    gLeafShape w h = true := by
  have hw4 : 4 ≤ w := by omega
  by_cases h7 : w ≤ 7
  · interval_cases w <;> interval_cases h
    exacts [gleaf_4_4, gleaf_5_4, gleaf_5_5, gleaf_6_4, gleaf_6_5, gleaf_6_6, gleaf_7_4, gleaf_7_5,
      gleaf_7_6, gleaf_7_7]
  · have hw : w = 8 ∨ w = 9 := by omega
    have hh : h ≤ 7 := by omega
    rcases hw with rfl | rfl <;> interval_cases h
    exacts [gleaf_8_4, gleaf_8_5, gleaf_8_6, gleaf_8_7, gleaf_9_4, gleaf_9_5, gleaf_9_6, gleaf_9_7]

theorem lookup_of_mem_keys {β : Type*} : ∀ {rows : List (ℕ × β)} {k : ℕ}, k ∈ rows.map Prod.fst →
    ∃ v, rows.lookup k = some v ∧ (k, v) ∈ rows
  | [], _, h => by simp at h
  | (k', v') :: rows, k, h => by
    by_cases hk : k = k'
    · subst hk; exact ⟨v', by simp [List.lookup], List.mem_cons_self⟩
    · have h' : k ∈ rows.map Prod.fst := by
        simp only [List.map_cons, List.mem_cons] at h
        rcases h with h | h
        · exact absurd h hk
        · exact h
      obtain ⟨v, hv, hm⟩ := lookup_of_mem_keys h'
      refine ⟨v, ?_, List.mem_cons_of_mem _ hm⟩
      simp only [List.lookup, hv]
      have : (k == k') = false := by simpa using hk
      rw [this]

/-- A pair stored in the one-path table (first cell first) has a valid entry. -/
theorem look5_cover {w h : ℕ} {a b : Cell} (h4 : 4 ≤ h) (hhw : h ≤ w)
    (hl : w ≤ 7 ∨ (w ≤ 9 ∧ h ≤ 7)) (ha : a.1 < w ∧ a.2 < h) (hb : b.1 < w ∧ b.2 < h)
    (hord : a.2 * w + a.1 < b.2 * w + b.1) (hc : Compat ⟨0, 0, w, h⟩ a b) :
    ∃ m, look5 w h a b = some m ∧ Cover ⟨0, 0, w, h⟩ [(a, b)] [decode (w * h - 1) a m] := by
  have hall := gLeafShape_ok h4 hhw hl
  unfold gLeafShape at hall
  revert hall
  cases hr : GLeafData.tabG.lookup (w * 32 + h) with
  | none => intro hall; exact absurd hall (by simp)
  | some rows =>
    intro hall
    simp only [Bool.and_eq_true, List.all_eq_true] at hall
    obtain ⟨hent, hsub⟩ := hall
    have hreq : key5 a b ∈ reqKeys w h := by
      unfold reqKeys
      simp only [List.mem_flatMap, List.mem_range, List.mem_filterMap]
      exact ⟨a.1, ha.1, a.2, ha.2, b.1, hb.1, b.2, hb.2, by rw [ite_eq_left ⟨hord, hc⟩]⟩
    have hk : key5 a b ∈ rows.map Prod.fst := by
      rw [beq_iff_eq] at hsub; rw [hsub]; exact hreq
    obtain ⟨m, hm, hmem⟩ := lookup_of_mem_keys hk
    have hv := hent _ hmem
    obtain ⟨e1, e2⟩ := key5_inv (a := a) (b := b) (by omega) (by omega) (by omega)
    dsimp only at hv
    rw [e1, e2] at hv
    refine ⟨m, ?_, coverB_sound hv⟩
    unfold look5
    rw [hr]
    simp [hm]

/-- A one-path leaf job on the box at the origin has a stored cover. -/
theorem leafRel_cover {w h : ℕ} {a b : Cell} (h4 : 4 ≤ h) (hhw : h ≤ w)
    (hl : w ≤ 7 ∨ (w ≤ 9 ∧ h ≤ 7)) (ha : a.1 < w ∧ a.2 < h) (hb : b.1 < w ∧ b.2 < h)
    (hab : a ≠ b) (hc : Compat ⟨0, 0, w, h⟩ a b) :
    ∃ P, leafRel w h a b = some P ∧ Cover ⟨0, 0, w, h⟩ [(a, b)] [P] := by
  unfold leafRel
  by_cases hord : a.2 * w + a.1 < b.2 * w + b.1
  · rw [ite_eq_left hord]
    obtain ⟨m, hm, hcov⟩ := look5_cover h4 hhw hl ha hb hord hc
    exact ⟨_, by rw [hm]; rfl, hcov⟩
  · rw [ite_eq_right hord]
    have hma : (⟨0, 0, w, h⟩ : Box).mem a := ⟨Nat.zero_le _, by simpa using ha.1, Nat.zero_le _, by simpa using ha.2⟩
    have hmb : (⟨0, 0, w, h⟩ : Box).mem b := ⟨Nat.zero_le _, by simpa using hb.1, Nat.zero_le _, by simpa using hb.2⟩
    have hne : a.2 * w + a.1 ≠ b.2 * w + b.1 := by
      intro he
      exact hab (idxB_inj hma hmb (by simp only [idxB, Nat.sub_zero]; exact he))
    have hord' : b.2 * w + b.1 < a.2 * w + a.1 := by
      generalize a.2 * w + a.1 = ia at hord hne
      generalize b.2 * w + b.1 = ib at hord hne
      omega
    have hc' : Compat ⟨0, 0, w, h⟩ b a :=
      ⟨fun hh => ⟨(hc.1 hh).2, (hc.1 hh).1⟩, fun hh => Ne.symm (hc.2 hh)⟩
    obtain ⟨m, hm, hcov⟩ := look5_cover h4 hhw hl hb ha hord' hc'
    exact ⟨_, by rw [hm]; rfl, hcov.reverse⟩

end StGilbert
