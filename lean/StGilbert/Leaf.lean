/-
SPDX-License-Identifier: CC0-1.0
Dedicated to the public domain under CC0 1.0 Universal.
-/
import StGilbert.Check
import StGilbert.Inv
import StGilbert.LeafData
import Mathlib.Tactic.IntervalCases

/-!
# Leaf jobs

`leaf1Shape w h` and `leaf2Shape cs M` run `chk1` and `chk2` on every leaf
job of one box shape; the kernel evaluates them (`decide +kernel`), one
theorem per shape. From them:

* `leaf1_cover`: a one-path corner job on a box with `h ≤ w ≤ 11` is covered
  by the stored path `leafPath1`;
* `leaf2_cover`: a two-path strip job of the U-turn rule with `M ≤ 11` is
  covered by the stored paths `stripPaths`.
-/

namespace StGilbert

def corners : List (Bool × Bool) := [(false, false), (true, false), (false, true), (true, true)]

theorem mem_corners (k : Bool × Bool) : k ∈ corners := by
  rcases k with ⟨_ | _, _ | _⟩ <;> simp [corners]

/-- The cells within distance 1 of corner `k` of the `w × h` box at the origin. -/
def nearCells (w h : ℕ) : Bool × Bool → List Cell
  | (false, false) => [(0, 0), (1, 0), (0, 1)]
  | (true, false) => [(w - 1, 0), (w - 2, 0), (w - 1, 1)]
  | (false, true) => [(0, h - 1), (1, h - 1), (0, h - 2)]
  | (true, true) => [(w - 1, h - 1), (w - 2, h - 1), (w - 1, h - 2)]

theorem mem_nearCells {w h : ℕ} {k : Bool × Bool} {p : Cell}
    (hp : NearC ⟨0, 0, w, h⟩ k p) : p ∈ nearCells w h k := by
  obtain ⟨hm, hd⟩ := hp
  dsimp only [Box.mem] at hm
  rcases k with ⟨_ | _, _ | _⟩ <;>
    dsimp only [cond] at hd <;>
    simp only [nearCells, List.mem_cons, List.not_mem_nil, Prod.ext_iff, or_false] <;> omega

/-- Key of a pair of cells in a leaf table. -/
def key4 (a b : Cell) : ℕ := ((a.1 * 12 + a.2) * 12 + b.1) * 12 + b.2

/-! ## One-path leaves -/

/-- The stored move word for the one-path job `a → b` on the `w × h` box. -/
def look1 (w h : ℕ) (a b : Cell) : ℕ :=
  (((LeafData.tab1.lookup (w * 12 + h)).getD []).lookup (key4 a b)).getD 0

/-- The stored path for the one-path job `a → b` on the `w × h` box at the
origin. -/
def leafPath1 (w h : ℕ) (a b : Cell) : List Cell := decode (w * h - 1) a (look1 w h a b)

/-- All one-path corner jobs on the `w × h` box at the origin pass `chk1`. -/
def leaf1Shape (w h : ℕ) : Bool :=
  corners.all fun ka => corners.all fun kb => (ka == kb) ||
    (nearCells w h ka).all fun a => (nearCells w h kb).all fun b =>
      !(decide (Compat ⟨0, 0, w, h⟩ a b)) || chk1 w h a b (look1 w h a b)

theorem leaf1_4_4 : leaf1Shape 4 4 = true := by decide +kernel
theorem leaf1_5_4 : leaf1Shape 5 4 = true := by decide +kernel
theorem leaf1_5_5 : leaf1Shape 5 5 = true := by decide +kernel
theorem leaf1_6_4 : leaf1Shape 6 4 = true := by decide +kernel
theorem leaf1_6_5 : leaf1Shape 6 5 = true := by decide +kernel
theorem leaf1_6_6 : leaf1Shape 6 6 = true := by decide +kernel
theorem leaf1_7_4 : leaf1Shape 7 4 = true := by decide +kernel
theorem leaf1_7_5 : leaf1Shape 7 5 = true := by decide +kernel
theorem leaf1_7_6 : leaf1Shape 7 6 = true := by decide +kernel
theorem leaf1_7_7 : leaf1Shape 7 7 = true := by decide +kernel
theorem leaf1_8_4 : leaf1Shape 8 4 = true := by decide +kernel
theorem leaf1_8_5 : leaf1Shape 8 5 = true := by decide +kernel
theorem leaf1_8_6 : leaf1Shape 8 6 = true := by decide +kernel
theorem leaf1_8_7 : leaf1Shape 8 7 = true := by decide +kernel
theorem leaf1_8_8 : leaf1Shape 8 8 = true := by decide +kernel
theorem leaf1_9_4 : leaf1Shape 9 4 = true := by decide +kernel
theorem leaf1_9_5 : leaf1Shape 9 5 = true := by decide +kernel
theorem leaf1_9_6 : leaf1Shape 9 6 = true := by decide +kernel
theorem leaf1_9_7 : leaf1Shape 9 7 = true := by decide +kernel
theorem leaf1_9_8 : leaf1Shape 9 8 = true := by decide +kernel
theorem leaf1_9_9 : leaf1Shape 9 9 = true := by decide +kernel
theorem leaf1_10_4 : leaf1Shape 10 4 = true := by decide +kernel
theorem leaf1_10_5 : leaf1Shape 10 5 = true := by decide +kernel
theorem leaf1_10_6 : leaf1Shape 10 6 = true := by decide +kernel
theorem leaf1_10_7 : leaf1Shape 10 7 = true := by decide +kernel
theorem leaf1_10_8 : leaf1Shape 10 8 = true := by decide +kernel
theorem leaf1_10_9 : leaf1Shape 10 9 = true := by decide +kernel
theorem leaf1_10_10 : leaf1Shape 10 10 = true := by decide +kernel
theorem leaf1_11_4 : leaf1Shape 11 4 = true := by decide +kernel
theorem leaf1_11_5 : leaf1Shape 11 5 = true := by decide +kernel
theorem leaf1_11_6 : leaf1Shape 11 6 = true := by decide +kernel
theorem leaf1_11_7 : leaf1Shape 11 7 = true := by decide +kernel
theorem leaf1_11_8 : leaf1Shape 11 8 = true := by decide +kernel
theorem leaf1_11_9 : leaf1Shape 11 9 = true := by decide +kernel
theorem leaf1_11_10 : leaf1Shape 11 10 = true := by decide +kernel
theorem leaf1_11_11 : leaf1Shape 11 11 = true := by decide +kernel

theorem leaf1Shape_ok {w h : ℕ} (h4 : 4 ≤ h) (hhw : h ≤ w) (hw : w ≤ 11) :
    leaf1Shape w h = true := by
  interval_cases w <;> interval_cases h
  exacts [leaf1_4_4, leaf1_5_4, leaf1_5_5, leaf1_6_4, leaf1_6_5, leaf1_6_6, leaf1_7_4, leaf1_7_5, leaf1_7_6, leaf1_7_7, leaf1_8_4, leaf1_8_5, leaf1_8_6, leaf1_8_7, leaf1_8_8, leaf1_9_4, leaf1_9_5, leaf1_9_6, leaf1_9_7, leaf1_9_8, leaf1_9_9, leaf1_10_4, leaf1_10_5, leaf1_10_6, leaf1_10_7, leaf1_10_8, leaf1_10_9, leaf1_10_10, leaf1_11_4, leaf1_11_5, leaf1_11_6, leaf1_11_7, leaf1_11_8, leaf1_11_9, leaf1_11_10, leaf1_11_11]

theorem leaf1_cover {w h : ℕ} {a b : Cell} (hinv : Inv1 ⟨0, 0, w, h⟩ a b) (hhw : h ≤ w)
    (hw : w ≤ 11) : Cover ⟨0, 0, w, h⟩ [(a, b)] [leafPath1 w h a b] := by
  obtain ⟨⟨_, hh4, _, _⟩, hc, ka, kb, hne, ha, hb⟩ := hinv
  have hall := leaf1Shape_ok hh4 hhw hw
  simp only [leaf1Shape, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, beq_iff_eq] at hall
  rcases hall ka (mem_corners ka) kb (mem_corners kb) with heq | hok
  · exact absurd heq hne
  rcases hok a (mem_nearCells ha) b (mem_nearCells hb) with hbad | hok
  · exact absurd hc hbad
  exact chk1_sound hok

/-! ## Two-path strip leaves -/

/-- Colour flip: 1 if `q` has the colour of `p`, else 0. Adding it to the row
of `q` gives a cell of the other colour. -/
def flipK (q p : Cell) : ℕ := if col q = col p then 1 else 0

/-- The strip's junction cell for path one, on the strip at the origin. -/
def sj1 (cs : ℕ) (A : Cell) : Cell := (cs - 1, flipK (cs - 1, 0) A)

/-- The strip's junction cell for path two, on the strip at the origin. -/
def sj2 (cs M : ℕ) (Bc : Cell) : Cell := (cs - 1, M - 1 - flipK (cs - 1, M - 1) Bc)

/-- Stored entry for the strip job: move count of path one, its word, the
word of path two. -/
def look2 (cs M : ℕ) (A Bc : Cell) : ℕ × ℕ × ℕ :=
  (((LeafData.tab2.lookup (cs * 12 + M)).getD []).lookup (key4 A Bc)).getD (0, 0, 0)

/-- The parent's colour condition, seen from the strip. -/
def StripCol (M : ℕ) (A Bc : Cell) : Prop :=
  col A ≠ col Bc ∨ (M % 2 = 1 ∧ col A = 0 ∧ col Bc = 0)

instance (M : ℕ) (A Bc : Cell) : Decidable (StripCol M A Bc) := by
  unfold StripCol; infer_instance

/-- All strip jobs on the `cs × M` strip at the origin pass `chk2`. -/
def leaf2Shape (cs M : ℕ) : Bool :=
  (nearCells cs M (false, false)).all fun A => (nearCells cs M (false, true)).all fun Bc =>
    !(decide (StripCol M A Bc)) ||
    chk2 cs M A (sj1 cs A) (sj2 cs M Bc) Bc (look2 cs M A Bc).1 (look2 cs M A Bc).2.1
      (look2 cs M A Bc).2.2

theorem leaf2_4_4 : leaf2Shape 4 4 = true := by decide +kernel
theorem leaf2_4_5 : leaf2Shape 4 5 = true := by decide +kernel
theorem leaf2_4_6 : leaf2Shape 4 6 = true := by decide +kernel
theorem leaf2_4_7 : leaf2Shape 4 7 = true := by decide +kernel
theorem leaf2_4_8 : leaf2Shape 4 8 = true := by decide +kernel
theorem leaf2_4_9 : leaf2Shape 4 9 = true := by decide +kernel
theorem leaf2_4_10 : leaf2Shape 4 10 = true := by decide +kernel
theorem leaf2_4_11 : leaf2Shape 4 11 = true := by decide +kernel
theorem leaf2_6_4 : leaf2Shape 6 4 = true := by decide +kernel
theorem leaf2_6_5 : leaf2Shape 6 5 = true := by decide +kernel
theorem leaf2_6_6 : leaf2Shape 6 6 = true := by decide +kernel
theorem leaf2_6_7 : leaf2Shape 6 7 = true := by decide +kernel
theorem leaf2_6_8 : leaf2Shape 6 8 = true := by decide +kernel
theorem leaf2_6_9 : leaf2Shape 6 9 = true := by decide +kernel
theorem leaf2_6_10 : leaf2Shape 6 10 = true := by decide +kernel
theorem leaf2_6_11 : leaf2Shape 6 11 = true := by decide +kernel
theorem leaf2_8_4 : leaf2Shape 8 4 = true := by decide +kernel
theorem leaf2_8_5 : leaf2Shape 8 5 = true := by decide +kernel
theorem leaf2_8_6 : leaf2Shape 8 6 = true := by decide +kernel
theorem leaf2_8_7 : leaf2Shape 8 7 = true := by decide +kernel
theorem leaf2_8_8 : leaf2Shape 8 8 = true := by decide +kernel
theorem leaf2_8_9 : leaf2Shape 8 9 = true := by decide +kernel
theorem leaf2_8_10 : leaf2Shape 8 10 = true := by decide +kernel
theorem leaf2_8_11 : leaf2Shape 8 11 = true := by decide +kernel
theorem leaf2_10_4 : leaf2Shape 10 4 = true := by decide +kernel
theorem leaf2_10_5 : leaf2Shape 10 5 = true := by decide +kernel
theorem leaf2_10_6 : leaf2Shape 10 6 = true := by decide +kernel
theorem leaf2_10_7 : leaf2Shape 10 7 = true := by decide +kernel
theorem leaf2_10_8 : leaf2Shape 10 8 = true := by decide +kernel
theorem leaf2_10_9 : leaf2Shape 10 9 = true := by decide +kernel
theorem leaf2_10_10 : leaf2Shape 10 10 = true := by decide +kernel
theorem leaf2_10_11 : leaf2Shape 10 11 = true := by decide +kernel

theorem leaf2Shape_ok {cs M : ℕ} (he : cs % 2 = 0) (h4 : 4 ≤ cs) (h10 : cs ≤ 10) (hM4 : 4 ≤ M)
    (hM : M ≤ 11) : leaf2Shape cs M = true := by
  interval_cases cs <;> interval_cases M <;> (try omega)
  exacts [leaf2_4_4, leaf2_4_5, leaf2_4_6, leaf2_4_7, leaf2_4_8, leaf2_4_9, leaf2_4_10, leaf2_4_11, leaf2_6_4, leaf2_6_5, leaf2_6_6, leaf2_6_7, leaf2_6_8, leaf2_6_9, leaf2_6_10, leaf2_6_11, leaf2_8_4, leaf2_8_5, leaf2_8_6, leaf2_8_7, leaf2_8_8, leaf2_8_9, leaf2_8_10, leaf2_8_11, leaf2_10_4, leaf2_10_5, leaf2_10_6, leaf2_10_7, leaf2_10_8, leaf2_10_9, leaf2_10_10, leaf2_10_11]

/-- The stored paths of the strip job on the `cs × M` strip at the origin. -/
def stripPaths0 (cs M : ℕ) (A Bc : Cell) : List (List Cell) :=
  [decode (look2 cs M A Bc).1 A (look2 cs M A Bc).2.1,
   decode (cs * M - (look2 cs M A Bc).1 - 2) (sj2 cs M Bc) (look2 cs M A Bc).2.2]

theorem leaf2_cover {cs M : ℕ} {A Bc : Cell} (he : cs % 2 = 0) (h4 : 4 ≤ cs) (h10 : cs ≤ 10)
    (hM4 : 4 ≤ M) (hM : M ≤ 11) (hA : NearC ⟨0, 0, cs, M⟩ (false, false) A)
    (hB : NearC ⟨0, 0, cs, M⟩ (false, true) Bc) (hc : StripCol M A Bc) :
    Cover ⟨0, 0, cs, M⟩ [(A, sj1 cs A), (sj2 cs M Bc, Bc)] (stripPaths0 cs M A Bc) := by
  have hall := leaf2Shape_ok he h4 h10 hM4 hM
  simp only [leaf2Shape, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not] at hall
  rcases hall A (mem_nearCells hA) Bc (mem_nearCells hB) with hbad | hok
  · exact absurd hc hbad
  exact chk2_sound hok

end StGilbert
