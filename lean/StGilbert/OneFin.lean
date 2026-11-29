/-
SPDX-License-Identifier: CC0-1.0
Dedicated to the public domain under CC0 1.0 Universal.
-/
import StGilbert.OneExist

/-!
# One interior end: the finite parts as statements

The per-shape kernel checks of `OneExist.lean` combined: every box with short
side at most 9 that is not a leaf passes `sFinOK` (S) and `zFinOK` (Z).
-/

namespace StGilbert

/-! ## The finite parts as statements -/

def sShapes : List (ℕ × ℕ) :=
  [(4, 10), (4, 11), (4, 12), (5, 10), (5, 11), (5, 12), (5, 13), (5, 14), (5, 15), (6, 10), (6, 11), (6, 12), (6, 13), (6, 14), (6, 15), (6, 16), (6, 17), (6, 18), (7, 10), (7, 11), (7, 12), (7, 13), (7, 14), (7, 15), (7, 16), (7, 17), (7, 18), (7, 19), (7, 20), (7, 21), (8, 8), (8, 9), (8, 10), (8, 11), (8, 12), (8, 13), (8, 14), (8, 15), (8, 16), (8, 17), (8, 18), (8, 19), (8, 20), (8, 21), (8, 22), (8, 23), (8, 24), (9, 8), (9, 9), (9, 10), (9, 11), (9, 12), (9, 13), (9, 14), (9, 15), (9, 16), (9, 17), (9, 18), (9, 19), (9, 20), (9, 21), (9, 22), (9, 23), (9, 24), (9, 25), (9, 26), (9, 27), (10, 4), (10, 5), (10, 6), (10, 7), (10, 8), (10, 9), (11, 4), (11, 5), (11, 6), (11, 7), (11, 8), (11, 9), (12, 4), (12, 5), (12, 6), (12, 7), (12, 8), (12, 9), (13, 5), (13, 6), (13, 7), (13, 8), (13, 9), (14, 5), (14, 6), (14, 7), (14, 8), (14, 9), (15, 5), (15, 6), (15, 7), (15, 8), (15, 9), (16, 6), (16, 7), (16, 8), (16, 9), (17, 6), (17, 7), (17, 8), (17, 9), (18, 6), (18, 7), (18, 8), (18, 9), (19, 7), (19, 8), (19, 9), (20, 7), (20, 8), (20, 9), (21, 7), (21, 8), (21, 9), (22, 8), (22, 9), (23, 8), (23, 9), (24, 8), (24, 9), (25, 9), (26, 9), (27, 9)]

def zShapes : List (ℕ × ℕ) :=
  [(8, 8), (9, 4), (9, 6), (9, 8), (10, 4), (10, 5), (10, 6), (10, 7), (10, 8), (10, 9), (11, 4), (11, 6), (11, 8), (12, 4), (12, 5), (12, 6), (12, 7), (12, 8), (12, 9), (13, 6), (13, 8), (14, 5), (14, 6), (14, 7), (14, 8), (14, 9), (15, 6), (15, 8), (16, 6), (16, 7), (16, 8), (16, 9), (17, 6), (17, 8), (18, 6), (18, 7), (18, 8), (18, 9), (19, 8), (20, 7), (20, 8), (20, 9), (21, 8), (22, 8), (22, 9), (23, 8), (24, 8), (24, 9), (26, 9)]

theorem sShapes_ok : sShapes.all (fun p => sFinOK p.1 p.2) = true := by
  simp only [sShapes, List.all_cons, List.all_nil, Bool.and_true, sFin_4_10, sFin_4_11, sFin_4_12, sFin_5_10, sFin_5_11, sFin_5_12, sFin_5_13, sFin_5_14, sFin_5_15, sFin_6_10, sFin_6_11, sFin_6_12, sFin_6_13, sFin_6_14, sFin_6_15, sFin_6_16, sFin_6_17, sFin_6_18, sFin_7_10, sFin_7_11, sFin_7_12, sFin_7_13, sFin_7_14, sFin_7_15, sFin_7_16, sFin_7_17, sFin_7_18, sFin_7_19, sFin_7_20, sFin_7_21, sFin_8_8, sFin_8_9, sFin_8_10, sFin_8_11, sFin_8_12, sFin_8_13, sFin_8_14, sFin_8_15, sFin_8_16, sFin_8_17, sFin_8_18, sFin_8_19, sFin_8_20, sFin_8_21, sFin_8_22, sFin_8_23, sFin_8_24, sFin_9_8, sFin_9_9, sFin_9_10, sFin_9_11, sFin_9_12, sFin_9_13, sFin_9_14, sFin_9_15, sFin_9_16, sFin_9_17, sFin_9_18, sFin_9_19, sFin_9_20, sFin_9_21, sFin_9_22, sFin_9_23, sFin_9_24, sFin_9_25, sFin_9_26, sFin_9_27, sFin_10_4, sFin_10_5, sFin_10_6, sFin_10_7, sFin_10_8, sFin_10_9, sFin_11_4, sFin_11_5, sFin_11_6, sFin_11_7, sFin_11_8, sFin_11_9, sFin_12_4, sFin_12_5, sFin_12_6, sFin_12_7, sFin_12_8, sFin_12_9, sFin_13_5, sFin_13_6, sFin_13_7, sFin_13_8, sFin_13_9, sFin_14_5, sFin_14_6, sFin_14_7, sFin_14_8, sFin_14_9, sFin_15_5, sFin_15_6, sFin_15_7, sFin_15_8, sFin_15_9, sFin_16_6, sFin_16_7, sFin_16_8, sFin_16_9, sFin_17_6, sFin_17_7, sFin_17_8, sFin_17_9, sFin_18_6, sFin_18_7, sFin_18_8, sFin_18_9, sFin_19_7, sFin_19_8, sFin_19_9, sFin_20_7, sFin_20_8, sFin_20_9, sFin_21_7, sFin_21_8, sFin_21_9, sFin_22_8, sFin_22_9, sFin_23_8, sFin_23_9, sFin_24_8, sFin_24_9, sFin_25_9, sFin_26_9, sFin_27_9]

theorem zShapes_ok : zShapes.all (fun p => zFinOK p.1 p.2) = true := by
  simp only [zShapes, List.all_cons, List.all_nil, Bool.and_true, zFin_8_8, zFin_9_4, zFin_9_6, zFin_9_8, zFin_10_4, zFin_10_5, zFin_10_6, zFin_10_7, zFin_10_8, zFin_10_9, zFin_11_4, zFin_11_6, zFin_11_8, zFin_12_4, zFin_12_5, zFin_12_6, zFin_12_7, zFin_12_8, zFin_12_9, zFin_13_6, zFin_13_8, zFin_14_5, zFin_14_6, zFin_14_7, zFin_14_8, zFin_14_9, zFin_15_6, zFin_15_8, zFin_16_6, zFin_16_7, zFin_16_8, zFin_16_9, zFin_17_6, zFin_17_8, zFin_18_6, zFin_18_7, zFin_18_8, zFin_18_9, zFin_19_8, zFin_20_7, zFin_20_8, zFin_20_9, zFin_21_8, zFin_22_8, zFin_22_9, zFin_23_8, zFin_24_8, zFin_24_9, zFin_26_9]

theorem sShapes_cover : ((List.range 28).all fun U => (List.range 28).all fun V =>
    !(decide (ShapeOK (boxO U V) ∧ min U V ≤ 9 ∧ ¬ sLeaf U V)) || sShapes.contains (U, V)) = true := by
  decide +kernel

theorem zShapes_cover : ((List.range 28).all fun U => (List.range 10).all fun V =>
    !(decide (ShapeOK (boxO U V) ∧ V ≤ U ∧ evenB (boxO U V) ∧ ¬ zLeaf U V)) || zShapes.contains (U, V)) = true := by
  decide +kernel

theorem sFinOK_of {U V : ℕ} (hs : ShapeOK (boxO U V)) (hm : min U V ≤ 9) (hl : ¬ sLeaf U V) :
    sFinOK U V = true := by
  have hU : U < 28 := by simp only [ShapeOK, boxO] at hs; omega
  have hV : V < 28 := by simp only [ShapeOK, boxO] at hs; omega
  have h1 := sShapes_cover
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not] at h1
  rcases h1 U hU V hV with h | h
  · exact absurd ⟨hs, hm, hl⟩ h
  · have h2 := sShapes_ok
    simp only [List.all_eq_true] at h2
    exact h2 (U, V) (List.elem_iff.1 h)

theorem zFinOK_of {U V : ℕ} (hs : ShapeOK (boxO U V)) (hVU : V ≤ U) (hV9 : V ≤ 9)
    (he : evenB (boxO U V)) (hl : ¬ zLeaf U V) : zFinOK U V = true := by
  have hU : U < 28 := by simp only [ShapeOK, boxO] at hs; omega
  have hV : V < 10 := by omega
  have h1 := zShapes_cover
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not] at h1
  rcases h1 U hU V hV with h | h
  · exact absurd ⟨hs, hVU, he, hl⟩ h
  · have h2 := zShapes_ok
    simp only [List.all_eq_true] at h2
    exact h2 (U, V) (List.elem_iff.1 h)

end StGilbert
