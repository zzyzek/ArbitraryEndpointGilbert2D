/-
SPDX-License-Identifier: CC0-1.0
Dedicated to the public domain under CC0 1.0 Universal.
-/
import StGilbert.TwoTSound
import StGilbert.TwoParity
import StGilbert.TwoMainW

/-!
# Both ends interior: when a T step returns a path

Sufficient conditions for each T step, in its frame:

* `tSep_ok`: the two one-interior jobs satisfy `InvS`.
* `tUturn_ok`: the corner job on the left part satisfies `Inv1`, the two
  one-interior jobs `InvS`.
* `tZoom_ok`: the quadrant is an `InvW` job (so some ports give a result,
  `wGo_complete`, and those ports are admissible, `wCover_adm`), and every
  admissible pair of ports comes from a colour bit whose corner jobs satisfy
  `Inv1`.
-/

namespace StGilbert.Two

/-! ## Cells of a U-turn and of a zoom -/

def uM0 (c : ℕ) (a : Bool) : Cell := pickC (c, 0) (c, 1) (if a then 0 else 1)
def uK0 (c : ℕ) (a : Bool) : Cell := (c - 1, (uM0 c a).2)
def uK1 (V c : ℕ) (a : Bool) : Cell :=
  pickC (c - 1, V - 1) (c - 1, V - 2) (if evenB ⟨0, 0, c, V⟩ then 1 - col (uK0 c a) else col (uK0 c a))
def uM1 (V c : ℕ) (a : Bool) : Cell := (c, (uK1 V c a).2)

theorem tUturn_eq (U V : ℕ) (s t : Cell) (c r : ℕ) (a : Bool) :
    tUturn U V s t c r a =
      if ¬ (c ≤ s.1 ∧ c ≤ t.1) then none else
      (cGo ⟨0, 0, c, V⟩ (uK0 c a) (uK1 V c a)).bind fun PC =>
        if s.2 < r ∧ r ≤ t.2 then
          (oneJob ⟨c, 0, U - c, r⟩ (uM0 c a) s true).bind fun P0 =>
            (oneJob ⟨c, r, U - c, V - r⟩ (uM1 V c a) t false).map fun P1 => P0 ++ PC ++ P1
        else if t.2 < r ∧ r ≤ s.2 then
          (oneJob ⟨c, r, U - c, V - r⟩ (uM1 V c a) s true).bind fun P1 =>
            (oneJob ⟨c, 0, U - c, r⟩ (uM0 c a) t false).map fun P0 => P1 ++ PC.reverse ++ P0
        else none := rfl

/-- Split `false`: port A of the quadrant from the bit, then the chain
through `R1` (right) and `R2` (top left) fixes port B. -/
def zPa0 (c : ℕ) (a : Bool) : Cell := pickC (c - 1, 0) (c - 1, 1) (if a then 0 else 1)
def zJ10 (c : ℕ) (a : Bool) : Cell := (c, (zPa0 c a).2)
def zG0 (U V c : ℕ) (a : Bool) : Cell :=
  pickC (c, V - 1) (c, V - 2)
    (if evenB ⟨c, 0, U - c, V⟩ then 1 - col (zJ10 c a) else col (zJ10 c a))
def zH10 (U V c : ℕ) (a : Bool) : Cell := (c - 1, (zG0 U V c a).2)
def zJ20 (U V c r : ℕ) (a : Bool) : Cell :=
  pickC (0, r) (1, r)
    (if evenB ⟨0, r, c, V - r⟩ then 1 - col (zH10 U V c a) else col (zH10 U V c a))
def zPb0 (U V c r : ℕ) (a : Bool) : Cell := ((zJ20 U V c r a).1, r - 1)

/-- Split `true`: port B of the quadrant from the bit, then the chain
through `R1` (top) and `R2` (bottom right) fixes port A. -/
def zPb1 (r : ℕ) (a : Bool) : Cell := pickC (0, r - 1) (1, r - 1) (if a then 0 else 1)
def zJ11 (r : ℕ) (a : Bool) : Cell := ((zPb1 r a).1, r)
def zG1 (U V r : ℕ) (a : Bool) : Cell :=
  pickC (U - 1, r) (U - 2, r)
    (if evenB ⟨0, r, U, V - r⟩ then 1 - col (zJ11 r a) else col (zJ11 r a))
def zH11 (U V r : ℕ) (a : Bool) : Cell := ((zG1 U V r a).1, r - 1)
def zJ21 (U V c r : ℕ) (a : Bool) : Cell :=
  pickC (c, 0) (c, 1)
    (if evenB ⟨c, 0, U - c, r⟩ then 1 - col (zH11 U V r a) else col (zH11 U V r a))
def zPa1 (U V c r : ℕ) (a : Bool) : Cell := (c - 1, (zJ21 U V c r a).2)

theorem tZoom_eq0 (n U V : ℕ) (s t : Cell) (c r : ℕ) (a : Bool) :
    tZoom n U V s t c r false a =
      if ¬ (s.1 < c ∧ s.2 < r ∧ t.1 < c ∧ t.2 < r) then none else
      (cGo ⟨c, 0, U - c, V⟩ (zJ10 c a) (zG0 U V c a)).bind fun P1 =>
        (cGo ⟨0, r, c, V - r⟩ (zH10 U V c a) (zJ20 U V c r a)).bind fun P2 =>
          (wGo n false c r s t (zPa0 c a) (zPb0 U V c r a)).map fun z =>
            if z.2.2 then z.1 ++ P2.reverse ++ P1.reverse ++ z.2.1 else z.1 ++ P1 ++ P2 ++ z.2.1 := rfl

theorem tZoom_eq1 (n U V : ℕ) (s t : Cell) (c r : ℕ) (a : Bool) :
    tZoom n U V s t c r true a =
      if ¬ (s.1 < c ∧ s.2 < r ∧ t.1 < c ∧ t.2 < r) then none else
      (cGo ⟨0, r, U, V - r⟩ (zJ11 r a) (zG1 U V r a)).bind fun P1 =>
        (cGo ⟨c, 0, U - c, r⟩ (zH11 U V r a) (zJ21 U V c r a)).bind fun P2 =>
          (wGo n false c r s t (zPa1 U V c r a) (zPb1 r a)).map fun z =>
            if z.2.2 then z.1 ++ P1 ++ P2 ++ z.2.1 else z.1 ++ P2.reverse ++ P1.reverse ++ z.2.1 := rfl

/-! ## Sufficient conditions -/

theorem tSep_ok_l {U V : ℕ} {s t : Cell} {c j : ℕ} (h1 : s.1 < c) (h2 : c ≤ t.1)
    (hL : InvS ⟨0, 0, c, V⟩ (c - 1, j) s) (hR : InvS ⟨c, 0, U - c, V⟩ (c, j) t) :
    (tSep U V s t c j).isSome := by
  unfold tSep
  obtain ⟨P1, h1'⟩ := Option.isSome_iff_exists.1 (oneJob_isSome (toP := true) hL)
  obtain ⟨P2, h2'⟩ := Option.isSome_iff_exists.1 (oneJob_isSome (toP := false) hR)
  simp [h1, h2, h1', h2']

theorem tSep_ok_r {U V : ℕ} {s t : Cell} {c j : ℕ} (h1 : t.1 < c) (h2 : c ≤ s.1)
    (hR : InvS ⟨c, 0, U - c, V⟩ (c, j) s) (hL : InvS ⟨0, 0, c, V⟩ (c - 1, j) t) :
    (tSep U V s t c j).isSome := by
  unfold tSep
  have hn : ¬ (s.1 < c ∧ c ≤ t.1) := by omega
  obtain ⟨P1, h1'⟩ := Option.isSome_iff_exists.1 (oneJob_isSome (toP := true) hR)
  obtain ⟨P2, h2'⟩ := Option.isSome_iff_exists.1 (oneJob_isSome (toP := false) hL)
  simp only [hn, ↓reduceIte, h1, h2, and_self, h1', h2', Option.bind_some, Option.map_some,
    Option.isSome_some]

theorem tUturn_ok_lo {U V : ℕ} {s t : Cell} {c r : ℕ} {a : Bool} (hin : c ≤ s.1 ∧ c ≤ t.1)
    (hC : Inv1 ⟨0, 0, c, V⟩ (uK0 c a) (uK1 V c a)) (hr1 : s.2 < r) (hr2 : r ≤ t.2)
    (h0 : InvS ⟨c, 0, U - c, r⟩ (uM0 c a) s) (h1 : InvS ⟨c, r, U - c, V - r⟩ (uM1 V c a) t) :
    (tUturn U V s t c r a).isSome := by
  rw [tUturn_eq]
  obtain ⟨PC, hPC⟩ := Option.isSome_iff_exists.1 (cGo_isSome hC)
  obtain ⟨P0, h0'⟩ := Option.isSome_iff_exists.1 (oneJob_isSome (toP := true) h0)
  obtain ⟨P1, h1'⟩ := Option.isSome_iff_exists.1 (oneJob_isSome (toP := false) h1)
  simp [hin, hPC, hr1, hr2, h0', h1']

theorem tUturn_ok_hi {U V : ℕ} {s t : Cell} {c r : ℕ} {a : Bool} (hin : c ≤ s.1 ∧ c ≤ t.1)
    (hC : Inv1 ⟨0, 0, c, V⟩ (uK0 c a) (uK1 V c a)) (hr1 : t.2 < r) (hr2 : r ≤ s.2)
    (h1 : InvS ⟨c, r, U - c, V - r⟩ (uM1 V c a) s) (h0 : InvS ⟨c, 0, U - c, r⟩ (uM0 c a) t) :
    (tUturn U V s t c r a).isSome := by
  rw [tUturn_eq]
  have hn : ¬ (s.2 < r ∧ r ≤ t.2) := by omega
  obtain ⟨PC, hPC⟩ := Option.isSome_iff_exists.1 (cGo_isSome hC)
  obtain ⟨P1, h1'⟩ := Option.isSome_iff_exists.1 (oneJob_isSome (toP := true) h1)
  obtain ⟨P0, h0'⟩ := Option.isSome_iff_exists.1 (oneJob_isSome (toP := false) h0)
  simp only [hin, and_self, not_true_eq_false, ↓reduceIte, hPC, Option.bind_some, hn, hr1, hr2,
    h1', h0', Option.map_some, Option.isSome_some]

/-- A zoom with split `false` returns a path for some bit, when the quadrant
is an `InvW` job and every admissible pair of ports comes from a bit whose
corner jobs are valid. -/
theorem tZoom_ok0 {n U V : ℕ} {s t : Cell} {c r : ℕ}
    (hin : s.1 < c ∧ s.2 < r ∧ t.1 < c ∧ t.2 < r) (hi : InvW false c r s t) (hn : c + r < n)
    (hprod : ∀ pa pb, IsPA c pa → IsPB false r pb → Adm s t pa pb →
      ∃ a, zPa0 c a = pa ∧ zPb0 U V c r a = pb ∧
        Inv1 ⟨c, 0, U - c, V⟩ (zJ10 c a) (zG0 U V c a) ∧
        Inv1 ⟨0, r, c, V - r⟩ (zH10 U V c a) (zJ20 U V c r a)) :
    ∃ a, (tZoom n U V s t c r false a).isSome := by
  obtain ⟨pa, pb, hpa, hpb, hsome⟩ := wGo_complete n false c r s t hn hi
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 hsome
  have hsh := hi.1
  have hev := hi.2.1
  simp only [ShapeOK, evenB, boxO] at hsh hev
  have hadm := wCover_adm hsh.1 hsh.2.1 hev (wGo_sound n _ _ _ _ _ _ _ _ hz)
  obtain ⟨a, ea, eb, h1, h2⟩ := hprod pa pb hpa hpb hadm
  refine ⟨a, ?_⟩
  rw [tZoom_eq0]
  obtain ⟨P1, hP1⟩ := Option.isSome_iff_exists.1 (cGo_isSome h1)
  obtain ⟨P2, hP2⟩ := Option.isSome_iff_exists.1 (cGo_isSome h2)
  simp [hin, hP1, hP2, ea, eb, hz]

/-- A zoom with split `true`: the same with the chain through the top and
the bottom right part. -/
theorem tZoom_ok1 {n U V : ℕ} {s t : Cell} {c r : ℕ}
    (hin : s.1 < c ∧ s.2 < r ∧ t.1 < c ∧ t.2 < r) (hi : InvW false c r s t) (hn : c + r < n)
    (hprod : ∀ pa pb, IsPA c pa → IsPB false r pb → Adm s t pa pb →
      ∃ a, zPa1 U V c r a = pa ∧ zPb1 r a = pb ∧
        Inv1 ⟨0, r, U, V - r⟩ (zJ11 r a) (zG1 U V r a) ∧
        Inv1 ⟨c, 0, U - c, r⟩ (zH11 U V r a) (zJ21 U V c r a)) :
    ∃ a, (tZoom n U V s t c r true a).isSome := by
  obtain ⟨pa, pb, hpa, hpb, hsome⟩ := wGo_complete n false c r s t hn hi
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 hsome
  have hsh := hi.1
  have hev := hi.2.1
  simp only [ShapeOK, evenB, boxO] at hsh hev
  have hadm := wCover_adm hsh.1 hsh.2.1 hev (wGo_sound n _ _ _ _ _ _ _ _ hz)
  obtain ⟨a, ea, eb, h1, h2⟩ := hprod pa pb hpa hpb hadm
  refine ⟨a, ?_⟩
  rw [tZoom_eq1]
  obtain ⟨P1, hP1⟩ := Option.isSome_iff_exists.1 (cGo_isSome h1)
  obtain ⟨P2, hP2⟩ := Option.isSome_iff_exists.1 (cGo_isSome h2)
  simp [hin, hP1, hP2, ea, eb, hz]

/-! ## Ports from the colour bit -/

theorem pickC_eq_of_col {x y1 y2 k : ℕ} {p : Cell} (hy : y2 = y1 + 1 ∨ y1 = y2 + 1)
    (hp : p = (x, y1) ∨ p = (x, y2)) (hk : col p = k) : pickC (x, y1) (x, y2) k = p := by
  unfold pickC col at *
  rcases hp with rfl | rfl <;> split_ifs <;> (simp only at *; all_goals first | rfl | omega)

theorem pickC_eq_of_col' {y x1 x2 k : ℕ} {p : Cell} (hx : x2 = x1 + 1 ∨ x1 = x2 + 1)
    (hp : p = (x1, y) ∨ p = (x2, y)) (hk : col p = k) : pickC (x1, y) (x2, y) k = p := by
  unfold pickC col at *
  rcases hp with rfl | rfl <;> split_ifs <;> (simp only at *; all_goals first | rfl | omega)

theorem pickC_col {a b : Cell} {k : ℕ} (hab : col a ≠ col b) (hk : k < 2) : col (pickC a b k) = k :=
  col_pickC hab hk

theorem pickC_cases {a b : Cell} {k : ℕ} : pickC a b k = a ∨ pickC a b k = b := pickC_mem

/-- Split `false`: with the outer parts' shapes and the parity condition,
every admissible pair of quadrant ports comes from a bit whose corner jobs
are valid. Even class: both outer parts even. Odd class (ends of colour 0):
exactly one outer part odd, and its corner has colour 0. -/
theorem zprod0 {U V c r : ℕ} {s t : Cell} (hc : 4 ≤ c) (hr : 4 ≤ r) (hUc : c + 4 ≤ U) (hVr : r + 4 ≤ V)
    (hR1 : ShapeOK ⟨c, 0, U - c, V⟩) (hR2 : ShapeOK ⟨0, r, c, V - r⟩)
    (hE : col s ≠ col t → evenB ⟨c, 0, U - c, V⟩ ∧ evenB ⟨0, r, c, V - r⟩)
    (hO : col s = col t → col s = 0 ∧ (evenB ⟨c, 0, U - c, V⟩ ↔ ¬ evenB ⟨0, r, c, V - r⟩) ∧
      (¬ evenB ⟨c, 0, U - c, V⟩ → c % 2 = 0) ∧ (¬ evenB ⟨0, r, c, V - r⟩ → r % 2 = 0)) :
    ∀ pa pb, IsPA c pa → IsPB false r pb → Adm s t pa pb →
      ∃ a, zPa0 c a = pa ∧ zPb0 U V c r a = pb ∧
        Inv1 ⟨c, 0, U - c, V⟩ (zJ10 c a) (zG0 U V c a) ∧
        Inv1 ⟨0, r, c, V - r⟩ (zH10 U V c a) (zJ20 U V c r a) := by
  intro pa pb hpa hpb hadm
  unfold IsPA at hpa
  unfold IsPB wB1 at hpb
  simp only [Bool.false_eq_true, ↓reduceIte] at hpb
  have cpa := col_lt pa
  have cpb := col_lt pb
  refine ⟨decide (col pa = 0), ?_⟩
  have ea : zPa0 c (decide (col pa = 0)) = pa := by
    unfold zPa0
    exact pickC_eq_of_col (by omega) hpa (by by_cases h : col pa = 0 <;> (simp [h]; all_goals omega))
  -- colours along the chain
  have hj1 : zJ10 c (decide (col pa = 0)) = (c, pa.2) := by unfold zJ10; rw [ea]
  have cj1 : col (zJ10 c (decide (col pa = 0))) = 1 - col pa := by
    rw [hj1]; unfold col; rcases hpa with rfl | rfl <;> simp only <;> omega
  set j1 := zJ10 c (decide (col pa = 0)) with hj1d
  set g := zG0 U V c (decide (col pa = 0)) with hgd
  have hg : g = (c, V - 1) ∨ g = (c, V - 2) := pickC_cases
  have cg : col g = (if evenB ⟨c, 0, U - c, V⟩ then 1 - col j1 else col j1) := by
    rw [hgd]; unfold zG0
    exact pickC_col (by unfold col; simp only; omega) (by split_ifs <;> have := col_lt j1 <;> omega)
  set h1 := zH10 U V c (decide (col pa = 0)) with hh1d
  have hh1 : h1 = (c - 1, g.2) := rfl
  have ch1 : col h1 = 1 - col g := by
    rw [hh1]; unfold col; rcases hg with e | e <;> rw [e] <;> simp only <;> omega
  set j2 := zJ20 U V c r (decide (col pa = 0)) with hj2d
  have hj2 : j2 = (0, r) ∨ j2 = (1, r) := pickC_cases
  have cj2 : col j2 = (if evenB ⟨0, r, c, V - r⟩ then 1 - col h1 else col h1) := by
    rw [hj2d]; unfold zJ20
    exact pickC_col (by unfold col; simp only; omega) (by split_ifs <;> have := col_lt h1 <;> omega)
  have hpb0 : zPb0 U V c r (decide (col pa = 0)) = (j2.1, r - 1) := rfl
  have cpb0 : col (zPb0 U V c r (decide (col pa = 0))) = 1 - col j2 := by
    rw [hpb0]; unfold col; rcases hj2 with e | e <;> rw [e] <;> simp only <;> omega
  have mpb0 : zPb0 U V c r (decide (col pa = 0)) = (0, r - 1) ∨
      zPb0 U V c r (decide (col pa = 0)) = (1, r - 1) := by
    rw [hpb0]; rcases hj2 with e | e <;> rw [e] <;> simp
  -- the colour of port B
  have hcolb : col (zPb0 U V c r (decide (col pa = 0))) = col pb := by
    rw [cpb0, cj2, ch1, cg, cj1]
    obtain ⟨hA1, hA2⟩ := hadm
    by_cases hst : col s = col t
    · obtain ⟨h0, hiff, hc0, hr0⟩ := hO hst
      have e1 := (hA1 hst).1
      have e2 := (hA1 hst).2
      by_cases hev : evenB ⟨c, 0, U - c, V⟩
      · have hev2 : ¬ evenB ⟨0, r, c, V - r⟩ := hiff.1 hev
        simp only [hev, hev2, ↓reduceIte]; omega
      · have hev2 : evenB ⟨0, r, c, V - r⟩ := by by_contra hh; exact hev (hiff.2 hh)
        simp only [hev, hev2, ↓reduceIte]; omega
    · obtain ⟨hev1, hev2⟩ := hE hst
      have := hA2 hst
      simp only [hev1, hev2, ↓reduceIte]; omega
  have eb : zPb0 U V c r (decide (col pa = 0)) = pb := by
    rcases mpb0 with e | e <;> rcases hpb with f | f <;> rw [e] at hcolb ⊢ <;> rw [f] at hcolb ⊢ <;>
      first | rfl | (unfold col at hcolb; simp only at hcolb; omega)
  have odd_of : ∀ {w h : ℕ}, ¬ (w * h % 2 = 0) → (w % 2 = 1 ∧ h % 2 = 1) := fun h => by
    by_contra hn; exact h (even_iff.2 hn)
  refine ⟨ea, eb, ?_, ?_⟩
  · -- the corner job on R1
    refine ⟨hR1, ?_, (false, false), (false, true), by simp, ?_, ?_⟩
    · unfold Compat
      by_cases hev : evenB ⟨c, 0, U - c, V⟩
      · have hne := even_iff.1 hev
        refine ⟨fun h => absurd h hne, fun _ => ?_⟩
        rw [cg]; simp only [hev, ↓reduceIte]; have := col_lt j1; omega
      · -- odd R1: only in the odd class; c even, j1 and g of colour 0
        have hodd := odd_of hev
        by_cases hst : col s = col t
        · obtain ⟨h0, -, hc0, -⟩ := hO hst
          have e1 := ((hadm.1) hst).1
          have hc0' := hc0 hev
          refine ⟨fun _ => ⟨?_, ?_⟩, fun hn => absurd hodd hn⟩
          · simp only; rw [cj1]; omega
          · simp only; rw [cg]; simp only [hev, ↓reduceIte]; rw [cj1]; omega
        · exact absurd (hE hst).1 hev
    · unfold NearC Box.mem; rw [hj1]; simp only [cond]; rcases hpa with rfl | rfl <;> simp only <;> omega
    · unfold NearC Box.mem; simp only [cond]; rcases hg with e | e <;> rw [e] <;> simp only <;> omega
  · -- the corner job on R2
    refine ⟨hR2, ?_, (true, true), (false, false), by simp, ?_, ?_⟩
    · unfold Compat
      by_cases hev : evenB ⟨0, r, c, V - r⟩
      · have hne := even_iff.1 hev
        refine ⟨fun h => absurd h hne, fun _ => ?_⟩
        rw [cj2]; simp only [hev, ↓reduceIte]; have := col_lt h1; omega
      · -- odd R2: only in the odd class; R1 even, r even, h1 and j2 of colour 0
        have hodd := odd_of hev
        by_cases hst : col s = col t
        · obtain ⟨h0, hiff, -, hr0⟩ := hO hst
          have e1 := ((hadm.1) hst).1
          have hev1 : evenB ⟨c, 0, U - c, V⟩ := hiff.2 hev
          have hr0' := hr0 hev
          have cg' : col g = 1 - col j1 := by rw [cg]; simp [hev1]
          refine ⟨fun _ => ⟨?_, ?_⟩, fun hn => absurd hodd hn⟩
          · simp only; rw [ch1, cg', cj1]; omega
          · simp only; rw [cj2]; simp only [hev, ↓reduceIte]; rw [ch1, cg', cj1]; omega
        · exact absurd (hE hst).2 hev
    · unfold NearC Box.mem; simp only [cond]; rw [hh1]; rcases hg with e | e <;> rw [e] <;> simp only <;> omega
    · unfold NearC Box.mem; simp only [cond]; rcases hj2 with e | e <;> rw [e] <;> simp only <;> omega

/-- Split `true`: the same with the chain through the top part `R1` and the
bottom right part `R2`, from port B. -/
theorem zprod1 {U V c r : ℕ} {s t : Cell} (hc : 4 ≤ c) (hr : 4 ≤ r) (hUc : c + 4 ≤ U) (hVr : r + 4 ≤ V)
    (hR1 : ShapeOK ⟨0, r, U, V - r⟩) (hR2 : ShapeOK ⟨c, 0, U - c, r⟩)
    (hE : col s ≠ col t → evenB ⟨0, r, U, V - r⟩ ∧ evenB ⟨c, 0, U - c, r⟩)
    (hO : col s = col t → col s = 0 ∧ (evenB ⟨0, r, U, V - r⟩ ↔ ¬ evenB ⟨c, 0, U - c, r⟩) ∧
      (¬ evenB ⟨0, r, U, V - r⟩ → r % 2 = 0) ∧ (¬ evenB ⟨c, 0, U - c, r⟩ → c % 2 = 0)) :
    ∀ pa pb, IsPA c pa → IsPB false r pb → Adm s t pa pb →
      ∃ a, zPa1 U V c r a = pa ∧ zPb1 r a = pb ∧
        Inv1 ⟨0, r, U, V - r⟩ (zJ11 r a) (zG1 U V r a) ∧
        Inv1 ⟨c, 0, U - c, r⟩ (zH11 U V r a) (zJ21 U V c r a) := by
  intro pa pb hpa hpb hadm
  unfold IsPA at hpa
  unfold IsPB wB1 at hpb
  simp only [Bool.false_eq_true, ↓reduceIte] at hpb
  have cpa := col_lt pa
  have cpb := col_lt pb
  refine ⟨decide (col pb = 0), ?_⟩
  have eb : zPb1 r (decide (col pb = 0)) = pb := by
    unfold zPb1
    exact pickC_eq_of_col' (by omega) hpb (by by_cases h : col pb = 0 <;> (simp [h]; all_goals omega))
  have hj1 : zJ11 r (decide (col pb = 0)) = (pb.1, r) := by unfold zJ11; rw [eb]
  have cj1 : col (zJ11 r (decide (col pb = 0))) = 1 - col pb := by
    rw [hj1]; unfold col; rcases hpb with rfl | rfl <;> simp only <;> omega
  set j1 := zJ11 r (decide (col pb = 0)) with hj1d
  set g := zG1 U V r (decide (col pb = 0)) with hgd
  have hg : g = (U - 1, r) ∨ g = (U - 2, r) := pickC_cases
  have cg : col g = (if evenB ⟨0, r, U, V - r⟩ then 1 - col j1 else col j1) := by
    rw [hgd]; unfold zG1
    exact pickC_col (by unfold col; simp only; omega) (by split_ifs <;> have := col_lt j1 <;> omega)
  set h1 := zH11 U V r (decide (col pb = 0)) with hh1d
  have hh1 : h1 = (g.1, r - 1) := rfl
  have ch1 : col h1 = 1 - col g := by
    rw [hh1]; unfold col; rcases hg with e | e <;> rw [e] <;> simp only <;> omega
  set j2 := zJ21 U V c r (decide (col pb = 0)) with hj2d
  have hj2 : j2 = (c, 0) ∨ j2 = (c, 1) := pickC_cases
  have cj2 : col j2 = (if evenB ⟨c, 0, U - c, r⟩ then 1 - col h1 else col h1) := by
    rw [hj2d]; unfold zJ21
    exact pickC_col (by unfold col; simp only; omega) (by split_ifs <;> have := col_lt h1 <;> omega)
  have hpa1 : zPa1 U V c r (decide (col pb = 0)) = (c - 1, j2.2) := rfl
  have cpa1 : col (zPa1 U V c r (decide (col pb = 0))) = 1 - col j2 := by
    rw [hpa1]; unfold col; rcases hj2 with e | e <;> rw [e] <;> simp only <;> omega
  have mpa1 : zPa1 U V c r (decide (col pb = 0)) = (c - 1, 0) ∨
      zPa1 U V c r (decide (col pb = 0)) = (c - 1, 1) := by
    rw [hpa1]; rcases hj2 with e | e <;> rw [e] <;> simp
  have hcola : col (zPa1 U V c r (decide (col pb = 0))) = col pa := by
    rw [cpa1, cj2, ch1, cg, cj1]
    obtain ⟨hA1, hA2⟩ := hadm
    by_cases hst : col s = col t
    · obtain ⟨h0, hiff, hr0, hc0⟩ := hO hst
      have e1 := (hA1 hst).1
      have e2 := (hA1 hst).2
      by_cases hev : evenB ⟨0, r, U, V - r⟩
      · have hev2 : ¬ evenB ⟨c, 0, U - c, r⟩ := hiff.1 hev
        simp only [hev, hev2, ↓reduceIte]; omega
      · have hev2 : evenB ⟨c, 0, U - c, r⟩ := by by_contra hh; exact hev (hiff.2 hh)
        simp only [hev, hev2, ↓reduceIte]; omega
    · obtain ⟨hev1, hev2⟩ := hE hst
      have := hA2 hst
      simp only [hev1, hev2, ↓reduceIte]; omega
  have ea : zPa1 U V c r (decide (col pb = 0)) = pa := by
    rcases mpa1 with e | e <;> rcases hpa with f | f <;> rw [e] at hcola ⊢ <;> rw [f] at hcola ⊢ <;>
      first | rfl | (unfold col at hcola; simp only at hcola; omega)
  have odd_of : ∀ {w h : ℕ}, ¬ (w * h % 2 = 0) → (w % 2 = 1 ∧ h % 2 = 1) := fun h => by
    by_contra hn; exact h (even_iff.2 hn)
  refine ⟨ea, eb, ?_, ?_⟩
  · -- the corner job on R1 (top)
    refine ⟨hR1, ?_, (false, false), (true, false), by simp, ?_, ?_⟩
    · unfold Compat
      by_cases hev : evenB ⟨0, r, U, V - r⟩
      · have hne := even_iff.1 hev
        refine ⟨fun h => absurd h hne, fun _ => ?_⟩
        rw [cg]; simp only [hev, ↓reduceIte]; have := col_lt j1; omega
      · have hodd := odd_of hev
        by_cases hst : col s = col t
        · obtain ⟨h0, -, hr0, -⟩ := hO hst
          have e2 := ((hadm.1) hst).2
          have hr0' := hr0 hev
          refine ⟨fun _ => ⟨?_, ?_⟩, fun hn => absurd hodd hn⟩
          · simp only; rw [cj1]; omega
          · simp only; rw [cg]; simp only [hev, ↓reduceIte]; rw [cj1]; omega
        · exact absurd (hE hst).1 hev
    · unfold NearC Box.mem; rw [hj1]; simp only [cond]; rcases hpb with rfl | rfl <;> simp only <;> omega
    · unfold NearC Box.mem; simp only [cond]; rcases hg with e | e <;> rw [e] <;> simp only <;> omega
  · -- the corner job on R2 (bottom right)
    refine ⟨hR2, ?_, (true, true), (false, false), by simp, ?_, ?_⟩
    · unfold Compat
      by_cases hev : evenB ⟨c, 0, U - c, r⟩
      · have hne := even_iff.1 hev
        refine ⟨fun h => absurd h hne, fun _ => ?_⟩
        rw [cj2]; simp only [hev, ↓reduceIte]; have := col_lt h1; omega
      · have hodd := odd_of hev
        by_cases hst : col s = col t
        · obtain ⟨h0, hiff, -, hc0⟩ := hO hst
          have e2 := ((hadm.1) hst).2
          have hev1 : evenB ⟨0, r, U, V - r⟩ := hiff.2 hev
          have hc0' := hc0 hev
          have cg' : col g = 1 - col j1 := by rw [cg]; simp [hev1]
          refine ⟨fun _ => ⟨?_, ?_⟩, fun hn => absurd hodd hn⟩
          · simp only; rw [ch1, cg', cj1]; omega
          · simp only; rw [cj2]; simp only [hev, ↓reduceIte]; rw [ch1, cg', cj1]; omega
        · exact absurd (hE hst).2 hev
    · unfold NearC Box.mem; simp only [cond]; rw [hh1]; rcases hg with e | e <;> rw [e] <;> simp only <;> omega
    · unfold NearC Box.mem; simp only [cond]; rcases hj2 with e | e <;> rw [e] <;> simp only <;> omega

end StGilbert.Two
