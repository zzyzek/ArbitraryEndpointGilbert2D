/-
SPDX-License-Identifier: CC0-1.0
Dedicated to the public domain under CC0 1.0 Universal.
-/
import StGilbert.OneSound
import Mathlib.Tactic.IntervalCases

/-!
# One interior end: existence of a plan

For every S job and every Z job that is not a leaf, the candidate list
holds a valid step. Boxes with short side at least 10: explicit witnesses
(`sTree`, `zTree`, long side first); proved by `omega`. Short side at most
9: kernel check (later in this file). Reference: `provable/witness.js`.
-/

namespace StGilbert

theorem midR_mem {c L : ℕ} (h1 : 4 ≤ c) (h2 : c + 4 ≤ L) (h3 : L ≤ 3 * c) (h4 : 3 * c ≤ 2 * L) :
    c ∈ midR L := by
  unfold midR; simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]; omega

theorem evenB_iff {x0 y0 w h : ℕ} : evenB ⟨x0, y0, w, h⟩ ↔ w % 2 = 0 ∨ h % 2 = 0 := by
  unfold evenB; dsimp only; rw [Nat.mul_mod]
  rcases Nat.mod_two_eq_zero_or_one w with h1 | h1 <;>
    rcases Nat.mod_two_eq_zero_or_one h with h2 | h2 <;> simp [h1, h2]

theorem sep_mem {U V c j : ℕ} (hc : c ∈ midR U) (hj : j ∈ [0, 1, V - 1, V - 2]) :
    (false, SStep.sep c j) ∈ sCands U V := by
  unfold sCands
  simp only [List.mem_append]
  refine Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ?_))))))))
  exact List.mem_map.2 ⟨_, List.mem_flatMap.2 ⟨c, hc, List.mem_map.2 ⟨j, hj, rfl⟩⟩, rfl⟩

theorem zoom_mem {U V c r : ℕ} (hc : c ∈ midR U) (hr : r ∈ midR V) :
    (false, SStep.zoom c r) ∈ sCands U V := by
  unfold sCands
  simp only [List.mem_append]
  refine Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ?_)))))))
  exact List.mem_map.2 ⟨_, List.mem_flatMap.2 ⟨c, hc, List.mem_map.2 ⟨r, hr, rfl⟩⟩, rfl⟩

theorem lsplit_mem {U V c r a b : ℕ} (hc : c ∈ midR U) (hr : r ∈ midR V) (ha : a ≤ 1) (hb : b ≤ 1) :
    (false, SStep.lsplit c r a b) ∈ sCands U V := by
  unfold sCands
  simp only [List.mem_append]
  refine Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ?_)))))
  refine List.mem_map.2 ⟨_, List.mem_flatMap.2 ⟨c, hc, List.mem_flatMap.2 ⟨r, hr, List.mem_map.2 ⟨(a, b), ?_, rfl⟩⟩⟩, rfl⟩
  interval_cases a <;> interval_cases b <;> simp


set_option maxHeartbeats 1000000 in
theorem sep_valid {U V a b p1 p2 c j : ℕ} (hVU : V ≤ U) (hV : 10 ≤ V) (hU3 : U ≤ 3 * V)
    (hpi : p1 + p2 ≤ 1) (hxU : a < U) (hxV : b < V)
    (hc : (U % 2 = 1 ∧ V % 2 = 1 → (p1 + p2) % 2 = 0 ∧ (a + b) % 2 = 0) ∧
      (¬(U % 2 = 1 ∧ V % 2 = 1) → (p1 + p2) % 2 ≠ (a + b) % 2))
    (hc0 : c % 2 = 0) (hcU : 3 * c ≤ U + 5) (hcl : U ≤ 3 * c) (h1 : c ≤ a)
    (hj : j = 0 ∨ j = 1 ∨ j = V - 1 ∨ j = V - 2) (hjc : (c - 1 + j) % 2 ≠ (p1 + p2) % 2)
    (hjx : ¬ (c = a ∧ j = b)) : sValid U V (p1, p2) (a, b) (.sep c j) := by
  simp only [sValid, ShapeOK, Compat, col, ne_eq, Prod.mk.injEq]
  omega

set_option maxHeartbeats 1000000 in
theorem lsplit_valid {U V a b p1 p2 c al be : ℕ} (hVU : V ≤ U) (hV : 10 ≤ V) (hU3 : U ≤ 3 * V)
    (hxV : b < V)
    (hc : (U % 2 = 1 ∧ V % 2 = 1 → (p1 + p2) % 2 = 0 ∧ (a + b) % 2 = 0) ∧
      (¬(U % 2 = 1 ∧ V % 2 = 1) → (p1 + p2) % 2 ≠ (a + b) % 2))
    (hc0 : c % 2 = 0) (hcU : 3 * c ≤ U + 5) (hcl : U ≤ 3 * c) (h1 : a < c) (h2 : V / 2 ≤ b)
    (hab : (U % 2 = 1 ∧ V % 2 = 1 ∧ al = 0 ∧ be = 0) ∨
      (¬(U % 2 = 1 ∧ V % 2 = 1) ∧ al = (p1 + p2) % 2 ∧ be = (V + (p1 + p2) % 2) % 2)) :
    sValid U V (p1, p2) (a, b) (.lsplit c (V / 2) al be) := by
  obtain ⟨hc1, hc2⟩ := hc
  simp only [sValid, ShapeOK, Compat, col, ne_eq, Prod.mk.injEq]
  have h4 : 4 ≤ c := by omega
  rcases hab with ⟨hU, hV', rfl, rfl⟩ | ⟨hne, rfl, rfl⟩
  · have := hc1 ⟨hU, hV'⟩
    clear hc1 hc2
    refine ⟨h1, h2, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
      omega
  · have := hc2 hne
    clear hc1 hc2
    refine ⟨h1, h2, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
      omega

set_option maxHeartbeats 1000000 in
theorem zoom_valid {U V a b c r : ℕ} (hVU : V ≤ U) (hV : 10 ≤ V) (hU3 : U ≤ 3 * V)
    (hxU : a < U) (hxV : b < V)
    (hc0 : c % 2 = 0) (hcU : 3 * c ≤ U + 11) (hcl : U ≤ 3 * c) (h1 : a < c)
    (hr : r = V / 2 ∨ r = V / 2 + 1) (h2 : b < r)
    (hcb : ¬ (a = c - 1 ∧ b ≤ 1)) (hrb : ¬ (a ≤ 1 ∧ b = r - 1)) {pi : Cell} :
    sValid U V pi (a, b) (.zoom c r) := by
  simp only [sValid, ShapeOK, evenB_iff, boxO, ne_eq, Prod.mk.injEq]
  omega

theorem sTree {U V : ℕ} {pi x : Cell} (hVU : V ≤ U) (hV : 10 ≤ V) (hU3 : U ≤ 3 * V)
    (hpi : pi.1 + pi.2 ≤ 1) (hxU : x.1 < U) (hxV : x.2 < V)
    (hc : Compat (boxO U V) pi x) :
    ∃ s, (false, s) ∈ sCands U V ∧ sValid U V pi x s := by
  obtain ⟨p1, p2⟩ := pi
  obtain ⟨a, b⟩ := x
  simp only at hpi hxU hxV
  unfold Compat col boxO at hc
  simp only at hc
  obtain ⟨cE, hcE0, hcE⟩ : ∃ cE, cE % 2 = 0 ∧ (cE = (U + 2) / 3 ∨ cE = (U + 2) / 3 + 1) := by
    by_cases ht : ((U + 2) / 3) % 2 = 0
    · exact ⟨_, ht, Or.inl rfl⟩
    · exact ⟨(U + 2) / 3 + 1, by omega, Or.inr rfl⟩
  have hcm : cE ∈ midR U := midR_mem (by omega) (by omega) (by omega) (by omega)
  by_cases h1 : cE ≤ a
  · obtain ⟨j, hj, hjc, hjx⟩ : ∃ j, (j = 0 ∨ j = 1 ∨ j = V - 1 ∨ j = V - 2) ∧
        (cE - 1 + j) % 2 ≠ (p1 + p2) % 2 ∧ ¬ (cE = a ∧ j = b) := by
      by_cases hb : cE = a ∧ b ≤ 1
      · by_cases hq : (cE - 1 + (V - 1)) % 2 ≠ (p1 + p2) % 2
        · exact ⟨V - 1, by omega, hq, by omega⟩
        · exact ⟨V - 2, by omega, by omega, by omega⟩
      · by_cases hq : (cE - 1 + 0) % 2 ≠ (p1 + p2) % 2
        · exact ⟨0, by omega, hq, by omega⟩
        · exact ⟨1, by omega, by omega, by omega⟩
    exact ⟨.sep cE j, sep_mem hcm (by simp only [List.mem_cons, List.not_mem_nil]; omega),
      sep_valid hVU hV hU3 hpi hxU hxV hc hcE0 (by omega) (by omega) h1 hj hjc hjx⟩
  · by_cases h2 : V / 2 ≤ b
    · have hrm : V / 2 ∈ midR V := midR_mem (by omega) (by omega) (by omega) (by omega)
      by_cases hodd : U % 2 = 1 ∧ V % 2 = 1
      · exact ⟨.lsplit cE (V / 2) 0 0, lsplit_mem hcm hrm (by omega) (by omega),
          lsplit_valid hVU hV hU3 hxV hc hcE0 (by omega) (by omega) (by omega) h2
            (Or.inl ⟨hodd.1, hodd.2, rfl, rfl⟩)⟩
      · exact ⟨.lsplit cE (V / 2) ((p1 + p2) % 2) ((V + (p1 + p2) % 2) % 2),
          lsplit_mem hcm hrm (by omega) (by omega),
          lsplit_valid hVU hV hU3 hxV hc hcE0 (by omega) (by omega) (by omega) h2
            (Or.inr ⟨hodd, rfl, rfl⟩)⟩
    · obtain ⟨c, hc0, hcc, hcb⟩ : ∃ c, c % 2 = 0 ∧ (c = cE ∨ c = cE + 2) ∧ ¬ (a = c - 1 ∧ b ≤ 1) := by
        by_cases hb : a = cE - 1 ∧ b ≤ 1
        · exact ⟨cE + 2, by omega, Or.inr rfl, by omega⟩
        · exact ⟨cE, hcE0, Or.inl rfl, hb⟩
      obtain ⟨r, hrr, hrb⟩ : ∃ r, (r = V / 2 ∨ r = V / 2 + 1) ∧ ¬ (a ≤ 1 ∧ b = r - 1) := by
        by_cases hb : a ≤ 1 ∧ b = V / 2 - 1
        · exact ⟨V / 2 + 1, Or.inr rfl, by omega⟩
        · exact ⟨V / 2, Or.inl rfl, hb⟩
      exact ⟨.zoom c r, zoom_mem (midR_mem (by omega) (by omega) (by omega) (by omega))
        (midR_mem (by omega) (by omega) (by omega) (by omega)),
        zoom_valid hVU hV hU3 hxU hxV hc0 (by omega) (by omega) (by omega) hrr (by omega) hcb hrb⟩

theorem vsplit_mem {U V c : ℕ} (hc : c ∈ midR U) : ZStep.vsplit c ∈ zCands U V := by
  unfold zCands; simp only [List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inr (List.mem_map.2 ⟨c, hc, rfl⟩))))

theorem zzoom_mem {U V c r : ℕ} (hc : c ∈ midR U) (hr : r ∈ midR V) : ZStep.zoom c r ∈ zCands U V := by
  unfold zCands; simp only [List.mem_append]
  exact Or.inl (Or.inl (Or.inr (List.mem_flatMap.2 ⟨c, hc, List.mem_map.2 ⟨r, hr, rfl⟩⟩)))

theorem vpeel_mem {U V c : ℕ} (hc : c ∈ midR U) : ZStep.vpeel c ∈ zCands U V := by
  unfold zCands; simp only [List.mem_append]
  exact Or.inl (Or.inr (List.mem_map.2 ⟨c, hc, rfl⟩))

set_option maxHeartbeats 1000000 in
theorem zzoom_valid {U V a b c r : ℕ} (hVU : V ≤ U) (hV : 10 ≤ V) (hU3 : U ≤ 3 * V)
    (hev : U % 2 = 0 ∨ V % 2 = 0) (hw : ¬ (3 * V < 2 * U ∨ V < 8))
    (hc0 : c % 2 = 0) (hr0 : r % 2 = 0)
    (hcl : U / 2 ≤ c + 1) (hcu : c ≤ U / 2 + 2) (hrl : V / 2 ≤ r + 1) (hru : r ≤ V / 2 + 2)
    (h1 : a < c) (h2 : b < r)
    (hcb : ¬ (a = c - 1 ∧ b ≤ 1)) (hrb : ¬ (a ≤ 1 ∧ b = r - 1)) :
    zValid U V (a, b) (.zoom c r) := by
  simp only [zValid, zWide, ShapeOK, evenB_iff, ne_eq, Prod.mk.injEq]
  omega

theorem zTree {U V : ℕ} {x : Cell} (hVU : V ≤ U) (hV : 10 ≤ V) (hU3 : U ≤ 3 * V)
    (hev : (U * V) % 2 = 0) (hxU : x.1 < U) (hxV : x.2 < V) :
    ∃ s ∈ zCands U V, zValid U V x s := by
  obtain ⟨a, b⟩ := x
  simp only at hxU hxV
  have hev' : U % 2 = 0 ∨ V % 2 = 0 := by
    rcases Nat.mod_two_eq_zero_or_one U with h | h
    · exact Or.inl h
    · right; rw [Nat.mul_mod, h, one_mul, Nat.mod_mod] at hev; exact hev
  obtain ⟨c, hc0, hcc⟩ : ∃ c, c % 2 = 0 ∧ (c = U / 2 ∨ c + 1 = U / 2) := by
    by_cases ht : (U / 2) % 2 = 0
    · exact ⟨_, ht, Or.inl rfl⟩
    · exact ⟨U / 2 - 1, by omega, Or.inr (by omega)⟩
  obtain ⟨r, hr0, hrr⟩ : ∃ r, r % 2 = 0 ∧ (r = V / 2 ∨ r + 1 = V / 2) := by
    by_cases ht : (V / 2) % 2 = 0
    · exact ⟨_, ht, Or.inl rfl⟩
    · exact ⟨V / 2 - 1, by omega, Or.inr (by omega)⟩
  have hcm : c ∈ midR U := midR_mem (by omega) (by omega) (by omega) (by omega)
  by_cases h1 : c ≤ a
  · refine ⟨.vsplit c, vsplit_mem hcm, ?_⟩
    simp only [zValid, ShapeOK, evenB_iff]
    omega
  · by_cases hw : zWide U V
    · by_cases hb : a = c - 1 ∧ b ≤ 1
      · refine ⟨.vpeel (c + 2), vpeel_mem (midR_mem (by omega) (by omega) (by omega) (by omega)), ?_⟩
        simp only [zValid, ShapeOK, evenB_iff, ne_eq, Prod.mk.injEq]
        omega
      · refine ⟨.vpeel c, vpeel_mem hcm, ?_⟩
        simp only [zValid, ShapeOK, evenB_iff, ne_eq, Prod.mk.injEq]
        omega
    · unfold zWide at hw
      by_cases h2 : r ≤ b
      · refine ⟨.vpeel c, vpeel_mem hcm, ?_⟩
        simp only [zValid, ShapeOK, evenB_iff, ne_eq, Prod.mk.injEq]
        omega
      · obtain ⟨c', hc'0, hc', hcb⟩ : ∃ c', c' % 2 = 0 ∧ (c' = c ∨ c' = c + 2) ∧ ¬ (a = c' - 1 ∧ b ≤ 1) := by
          by_cases hb : a = c - 1 ∧ b ≤ 1
          · exact ⟨c + 2, by omega, Or.inr rfl, by omega⟩
          · exact ⟨c, hc0, Or.inl rfl, hb⟩
        obtain ⟨r', hr'0, hr', hrb⟩ : ∃ r', r' % 2 = 0 ∧ (r' = r ∨ r' = r + 2) ∧ ¬ (a ≤ 1 ∧ b = r' - 1) := by
          by_cases hb : a ≤ 1 ∧ b = r - 1
          · exact ⟨r + 2, by omega, Or.inr rfl, by omega⟩
          · exact ⟨r, hr0, Or.inl rfl, hb⟩
        exact ⟨.zoom c' r', zzoom_mem (midR_mem (by omega) (by omega) (by omega) (by omega))
          (midR_mem (by omega) (by omega) (by omega) (by omega)),
          zzoom_valid hVU hV hU3 hev' hw hc'0 hr'0 (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) hcb hrb⟩

/-! ## Short side at most 9: kernel check -/

def sPiCells : List Cell := [(0, 0), (1, 0), (0, 1)]

def cellsUV (U V : ℕ) : List Cell := (List.range V).flatMap fun b => (List.range U).map fun a => (a, b)

theorem mem_cellsUV {U V : ℕ} {p : Cell} (h1 : p.1 < U) (h2 : p.2 < V) : p ∈ cellsUV U V := by
  unfold cellsUV
  simp only [List.mem_flatMap, List.mem_range, List.mem_map]
  exact ⟨p.2, h2, p.1, h1, rfl⟩

/-- Every S state on `U × V` at the origin has a valid candidate. -/
def sFinOK (U V : ℕ) : Bool :=
  sPiCells.all fun pi => (cellsUV U V).all fun x =>
    !(decide (x ≠ pi ∧ Compat (boxO U V) pi x)) || (sCands U V).any (sValidO U V pi x)

/-- Every Z state on `U × V` at the origin has a valid candidate. -/
def zFinOK (U V : ℕ) : Bool :=
  (cellsUV U V).all fun x =>
    !(decide (x ≠ (U - 1, 0) ∧ x ≠ (U - 1, 1) ∧ x ≠ (0, V - 1) ∧ x ≠ (1, V - 1))) ||
      (zCands U V).any fun s => decide (zValid U V x s)

/-! Per-shape kernel checks (one theorem per box keeps the kernel small). -/

set_option maxRecDepth 100000

theorem sFin_4_10 : sFinOK 4 10 = true := by decide +kernel
theorem sFin_4_11 : sFinOK 4 11 = true := by decide +kernel
theorem sFin_4_12 : sFinOK 4 12 = true := by decide +kernel
theorem sFin_5_10 : sFinOK 5 10 = true := by decide +kernel
theorem sFin_5_11 : sFinOK 5 11 = true := by decide +kernel
theorem sFin_5_12 : sFinOK 5 12 = true := by decide +kernel
theorem sFin_5_13 : sFinOK 5 13 = true := by decide +kernel
theorem sFin_5_14 : sFinOK 5 14 = true := by decide +kernel
theorem sFin_5_15 : sFinOK 5 15 = true := by decide +kernel
theorem sFin_6_10 : sFinOK 6 10 = true := by decide +kernel
theorem sFin_6_11 : sFinOK 6 11 = true := by decide +kernel
theorem sFin_6_12 : sFinOK 6 12 = true := by decide +kernel
theorem sFin_6_13 : sFinOK 6 13 = true := by decide +kernel
theorem sFin_6_14 : sFinOK 6 14 = true := by decide +kernel
theorem sFin_6_15 : sFinOK 6 15 = true := by decide +kernel
theorem sFin_6_16 : sFinOK 6 16 = true := by decide +kernel
theorem sFin_6_17 : sFinOK 6 17 = true := by decide +kernel
theorem sFin_6_18 : sFinOK 6 18 = true := by decide +kernel
theorem sFin_7_10 : sFinOK 7 10 = true := by decide +kernel
theorem sFin_7_11 : sFinOK 7 11 = true := by decide +kernel
theorem sFin_7_12 : sFinOK 7 12 = true := by decide +kernel
theorem sFin_7_13 : sFinOK 7 13 = true := by decide +kernel
theorem sFin_7_14 : sFinOK 7 14 = true := by decide +kernel
theorem sFin_7_15 : sFinOK 7 15 = true := by decide +kernel
theorem sFin_7_16 : sFinOK 7 16 = true := by decide +kernel
theorem sFin_7_17 : sFinOK 7 17 = true := by decide +kernel
theorem sFin_7_18 : sFinOK 7 18 = true := by decide +kernel
theorem sFin_7_19 : sFinOK 7 19 = true := by decide +kernel
theorem sFin_7_20 : sFinOK 7 20 = true := by decide +kernel
theorem sFin_7_21 : sFinOK 7 21 = true := by decide +kernel
theorem sFin_8_8 : sFinOK 8 8 = true := by decide +kernel
theorem sFin_8_9 : sFinOK 8 9 = true := by decide +kernel
theorem sFin_8_10 : sFinOK 8 10 = true := by decide +kernel
theorem sFin_8_11 : sFinOK 8 11 = true := by decide +kernel
theorem sFin_8_12 : sFinOK 8 12 = true := by decide +kernel
theorem sFin_8_13 : sFinOK 8 13 = true := by decide +kernel
theorem sFin_8_14 : sFinOK 8 14 = true := by decide +kernel
theorem sFin_8_15 : sFinOK 8 15 = true := by decide +kernel
theorem sFin_8_16 : sFinOK 8 16 = true := by decide +kernel
theorem sFin_8_17 : sFinOK 8 17 = true := by decide +kernel
theorem sFin_8_18 : sFinOK 8 18 = true := by decide +kernel
theorem sFin_8_19 : sFinOK 8 19 = true := by decide +kernel
theorem sFin_8_20 : sFinOK 8 20 = true := by decide +kernel
theorem sFin_8_21 : sFinOK 8 21 = true := by decide +kernel
theorem sFin_8_22 : sFinOK 8 22 = true := by decide +kernel
theorem sFin_8_23 : sFinOK 8 23 = true := by decide +kernel
theorem sFin_8_24 : sFinOK 8 24 = true := by decide +kernel
theorem sFin_9_8 : sFinOK 9 8 = true := by decide +kernel
theorem sFin_9_9 : sFinOK 9 9 = true := by decide +kernel
theorem sFin_9_10 : sFinOK 9 10 = true := by decide +kernel
theorem sFin_9_11 : sFinOK 9 11 = true := by decide +kernel
theorem sFin_9_12 : sFinOK 9 12 = true := by decide +kernel
theorem sFin_9_13 : sFinOK 9 13 = true := by decide +kernel
theorem sFin_9_14 : sFinOK 9 14 = true := by decide +kernel
theorem sFin_9_15 : sFinOK 9 15 = true := by decide +kernel
theorem sFin_9_16 : sFinOK 9 16 = true := by decide +kernel
theorem sFin_9_17 : sFinOK 9 17 = true := by decide +kernel
theorem sFin_9_18 : sFinOK 9 18 = true := by decide +kernel
theorem sFin_9_19 : sFinOK 9 19 = true := by decide +kernel
theorem sFin_9_20 : sFinOK 9 20 = true := by decide +kernel
theorem sFin_9_21 : sFinOK 9 21 = true := by decide +kernel
theorem sFin_9_22 : sFinOK 9 22 = true := by decide +kernel
theorem sFin_9_23 : sFinOK 9 23 = true := by decide +kernel
theorem sFin_9_24 : sFinOK 9 24 = true := by decide +kernel
theorem sFin_9_25 : sFinOK 9 25 = true := by decide +kernel
theorem sFin_9_26 : sFinOK 9 26 = true := by decide +kernel
theorem sFin_9_27 : sFinOK 9 27 = true := by decide +kernel
theorem sFin_10_4 : sFinOK 10 4 = true := by decide +kernel
theorem sFin_10_5 : sFinOK 10 5 = true := by decide +kernel
theorem sFin_10_6 : sFinOK 10 6 = true := by decide +kernel
theorem sFin_10_7 : sFinOK 10 7 = true := by decide +kernel
theorem sFin_10_8 : sFinOK 10 8 = true := by decide +kernel
theorem sFin_10_9 : sFinOK 10 9 = true := by decide +kernel
theorem sFin_11_4 : sFinOK 11 4 = true := by decide +kernel
theorem sFin_11_5 : sFinOK 11 5 = true := by decide +kernel
theorem sFin_11_6 : sFinOK 11 6 = true := by decide +kernel
theorem sFin_11_7 : sFinOK 11 7 = true := by decide +kernel
theorem sFin_11_8 : sFinOK 11 8 = true := by decide +kernel
theorem sFin_11_9 : sFinOK 11 9 = true := by decide +kernel
theorem sFin_12_4 : sFinOK 12 4 = true := by decide +kernel
theorem sFin_12_5 : sFinOK 12 5 = true := by decide +kernel
theorem sFin_12_6 : sFinOK 12 6 = true := by decide +kernel
theorem sFin_12_7 : sFinOK 12 7 = true := by decide +kernel
theorem sFin_12_8 : sFinOK 12 8 = true := by decide +kernel
theorem sFin_12_9 : sFinOK 12 9 = true := by decide +kernel
theorem sFin_13_5 : sFinOK 13 5 = true := by decide +kernel
theorem sFin_13_6 : sFinOK 13 6 = true := by decide +kernel
theorem sFin_13_7 : sFinOK 13 7 = true := by decide +kernel
theorem sFin_13_8 : sFinOK 13 8 = true := by decide +kernel
theorem sFin_13_9 : sFinOK 13 9 = true := by decide +kernel
theorem sFin_14_5 : sFinOK 14 5 = true := by decide +kernel
theorem sFin_14_6 : sFinOK 14 6 = true := by decide +kernel
theorem sFin_14_7 : sFinOK 14 7 = true := by decide +kernel
theorem sFin_14_8 : sFinOK 14 8 = true := by decide +kernel
theorem sFin_14_9 : sFinOK 14 9 = true := by decide +kernel
theorem sFin_15_5 : sFinOK 15 5 = true := by decide +kernel
theorem sFin_15_6 : sFinOK 15 6 = true := by decide +kernel
theorem sFin_15_7 : sFinOK 15 7 = true := by decide +kernel
theorem sFin_15_8 : sFinOK 15 8 = true := by decide +kernel
theorem sFin_15_9 : sFinOK 15 9 = true := by decide +kernel
theorem sFin_16_6 : sFinOK 16 6 = true := by decide +kernel
theorem sFin_16_7 : sFinOK 16 7 = true := by decide +kernel
theorem sFin_16_8 : sFinOK 16 8 = true := by decide +kernel
theorem sFin_16_9 : sFinOK 16 9 = true := by decide +kernel
theorem sFin_17_6 : sFinOK 17 6 = true := by decide +kernel
theorem sFin_17_7 : sFinOK 17 7 = true := by decide +kernel
theorem sFin_17_8 : sFinOK 17 8 = true := by decide +kernel
theorem sFin_17_9 : sFinOK 17 9 = true := by decide +kernel
theorem sFin_18_6 : sFinOK 18 6 = true := by decide +kernel
theorem sFin_18_7 : sFinOK 18 7 = true := by decide +kernel
theorem sFin_18_8 : sFinOK 18 8 = true := by decide +kernel
theorem sFin_18_9 : sFinOK 18 9 = true := by decide +kernel
theorem sFin_19_7 : sFinOK 19 7 = true := by decide +kernel
theorem sFin_19_8 : sFinOK 19 8 = true := by decide +kernel
theorem sFin_19_9 : sFinOK 19 9 = true := by decide +kernel
theorem sFin_20_7 : sFinOK 20 7 = true := by decide +kernel
theorem sFin_20_8 : sFinOK 20 8 = true := by decide +kernel
theorem sFin_20_9 : sFinOK 20 9 = true := by decide +kernel
theorem sFin_21_7 : sFinOK 21 7 = true := by decide +kernel
theorem sFin_21_8 : sFinOK 21 8 = true := by decide +kernel
theorem sFin_21_9 : sFinOK 21 9 = true := by decide +kernel
theorem sFin_22_8 : sFinOK 22 8 = true := by decide +kernel
theorem sFin_22_9 : sFinOK 22 9 = true := by decide +kernel
theorem sFin_23_8 : sFinOK 23 8 = true := by decide +kernel
theorem sFin_23_9 : sFinOK 23 9 = true := by decide +kernel
theorem sFin_24_8 : sFinOK 24 8 = true := by decide +kernel
theorem sFin_24_9 : sFinOK 24 9 = true := by decide +kernel
theorem sFin_25_9 : sFinOK 25 9 = true := by decide +kernel
theorem sFin_26_9 : sFinOK 26 9 = true := by decide +kernel
theorem sFin_27_9 : sFinOK 27 9 = true := by decide +kernel

theorem zFin_8_8 : zFinOK 8 8 = true := by decide +kernel
theorem zFin_9_4 : zFinOK 9 4 = true := by decide +kernel
theorem zFin_9_6 : zFinOK 9 6 = true := by decide +kernel
theorem zFin_9_8 : zFinOK 9 8 = true := by decide +kernel
theorem zFin_10_4 : zFinOK 10 4 = true := by decide +kernel
theorem zFin_10_5 : zFinOK 10 5 = true := by decide +kernel
theorem zFin_10_6 : zFinOK 10 6 = true := by decide +kernel
theorem zFin_10_7 : zFinOK 10 7 = true := by decide +kernel
theorem zFin_10_8 : zFinOK 10 8 = true := by decide +kernel
theorem zFin_10_9 : zFinOK 10 9 = true := by decide +kernel
theorem zFin_11_4 : zFinOK 11 4 = true := by decide +kernel
theorem zFin_11_6 : zFinOK 11 6 = true := by decide +kernel
theorem zFin_11_8 : zFinOK 11 8 = true := by decide +kernel
theorem zFin_12_4 : zFinOK 12 4 = true := by decide +kernel
theorem zFin_12_5 : zFinOK 12 5 = true := by decide +kernel
theorem zFin_12_6 : zFinOK 12 6 = true := by decide +kernel
theorem zFin_12_7 : zFinOK 12 7 = true := by decide +kernel
theorem zFin_12_8 : zFinOK 12 8 = true := by decide +kernel
theorem zFin_12_9 : zFinOK 12 9 = true := by decide +kernel
theorem zFin_13_6 : zFinOK 13 6 = true := by decide +kernel
theorem zFin_13_8 : zFinOK 13 8 = true := by decide +kernel
theorem zFin_14_5 : zFinOK 14 5 = true := by decide +kernel
theorem zFin_14_6 : zFinOK 14 6 = true := by decide +kernel
theorem zFin_14_7 : zFinOK 14 7 = true := by decide +kernel
theorem zFin_14_8 : zFinOK 14 8 = true := by decide +kernel
theorem zFin_14_9 : zFinOK 14 9 = true := by decide +kernel
theorem zFin_15_6 : zFinOK 15 6 = true := by decide +kernel
theorem zFin_15_8 : zFinOK 15 8 = true := by decide +kernel
theorem zFin_16_6 : zFinOK 16 6 = true := by decide +kernel
theorem zFin_16_7 : zFinOK 16 7 = true := by decide +kernel
theorem zFin_16_8 : zFinOK 16 8 = true := by decide +kernel
theorem zFin_16_9 : zFinOK 16 9 = true := by decide +kernel
theorem zFin_17_6 : zFinOK 17 6 = true := by decide +kernel
theorem zFin_17_8 : zFinOK 17 8 = true := by decide +kernel
theorem zFin_18_6 : zFinOK 18 6 = true := by decide +kernel
theorem zFin_18_7 : zFinOK 18 7 = true := by decide +kernel
theorem zFin_18_8 : zFinOK 18 8 = true := by decide +kernel
theorem zFin_18_9 : zFinOK 18 9 = true := by decide +kernel
theorem zFin_19_8 : zFinOK 19 8 = true := by decide +kernel
theorem zFin_20_7 : zFinOK 20 7 = true := by decide +kernel
theorem zFin_20_8 : zFinOK 20 8 = true := by decide +kernel
theorem zFin_20_9 : zFinOK 20 9 = true := by decide +kernel
theorem zFin_21_8 : zFinOK 21 8 = true := by decide +kernel
theorem zFin_22_8 : zFinOK 22 8 = true := by decide +kernel
theorem zFin_22_9 : zFinOK 22 9 = true := by decide +kernel
theorem zFin_23_8 : zFinOK 23 8 = true := by decide +kernel
theorem zFin_24_8 : zFinOK 24 8 = true := by decide +kernel
theorem zFin_24_9 : zFinOK 24 9 = true := by decide +kernel
theorem zFin_26_9 : zFinOK 26 9 = true := by decide +kernel


end StGilbert
