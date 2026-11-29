/-
SPDX-License-Identifier: CC0-1.0
Dedicated to the public domain under CC0 1.0 Universal.
-/
import StGilbert.TwoTComplete
import StGilbert.TwoTCore

/-!
# Both ends interior: witnesses for the T job

Steps of `tCands` that return a path, by kind: a sep at a cut at least two
columns from both ends (`wit_sepx`, `wit_sepy`), a zoom with both cuts even
(`wit_zoom…`), a U-turn (`wit_uturn…`). The coverage argument (some witness
applies to every large T job) is in `TwoTMain.lean`. Reference:
`provable/twit_t.js` (options MINIMAL STRICT).
-/

namespace StGilbert.Two

/-! ## Candidates -/

theorem mem_tCuts {L c : ℕ} (h1 : 4 ≤ c) (h2 : c + 4 ≤ L) : c ∈ tCuts L := by
  unfold tCuts; simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]; omega

theorem sep_mem {U V : ℕ} {sw : Bool} {c j : ℕ} (hc : c ∈ tCuts (if sw then V else U))
    (hj : j = 0 ∨ j = 1 ∨ j = (if sw then U else V) - 1 ∨ j = (if sw then U else V) - 2) :
    TStep.sep sw c j ∈ tCands U V := by
  unfold tCands
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_cons, List.not_mem_nil]
  left; left
  refine ⟨sw, by cases sw <;> simp, c, hc, j, by rcases hj with h | h | h | h <;> simp [h], rfl⟩

theorem zoom_mem {U V : ℕ} {k : Bool × Bool} {c r : ℕ} {sp a : Bool} (hc : c ∈ tCuts U)
    (hr : r ∈ tCuts V) : TStep.zoom k c r sp a ∈ tCands U V := by
  unfold tCands
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_cons, List.not_mem_nil]
  left; right
  obtain ⟨k1, k2⟩ := k
  refine ⟨(k1, k2), by cases k1 <;> cases k2 <;> simp, c, hc, r, hr, sp, by cases sp <;> simp,
    a, by cases a <;> simp, rfl⟩

theorem uturn_mem {U V : ℕ} {k : Bool × Bool} {sw : Bool} {c r : ℕ} {a : Bool}
    (hc : c ∈ tCuts (if sw then V else U)) (hr : r ∈ tCuts (if sw then U else V)) :
    TStep.uturn k sw c r a ∈ tCands U V := by
  unfold tCands
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_cons, List.not_mem_nil]
  right
  obtain ⟨k1, k2⟩ := k
  refine ⟨((k1, k2), sw), by cases k1 <;> cases k2 <;> cases sw <;> simp, c, hc, r, hr, a,
    by cases a <;> simp, rfl⟩

/-- A candidate step that returns a path makes `tCan` return a path. -/
theorem tCan_of_step {U V : ℕ} {s t : Cell} {st : TStep} (hs : (boxO U V).mem s) (ht : (boxO U V).mem t)
    (hst : st ∈ tCands U V) (h : (tRun (U + V + 1) U V s t st).isSome) : (tCan U V s t).isSome := by
  unfold tCan
  simp only [hs, ht, and_self, ↓reduceIte]
  rw [List.findSome?_isSome_iff]
  exact ⟨st, mem_tCandsOrd hst, h⟩

/-! ## Frames -/

theorem ffr_id {U V : ℕ} {p : Cell} (hp : (boxO U V).mem p) : ffr (boxO U V) (false, false) false p = p := by
  obtain ⟨x, y⟩ := p
  simp only [ffr, boxO, cond, Bool.false_eq_true, ↓reduceIte, Nat.sub_zero]

theorem ffr_swap {U V : ℕ} {p : Cell} : ffr (boxO U V) (false, false) true p = (p.2, p.1) := by
  obtain ⟨x, y⟩ := p
  simp only [ffr, boxO, cond, ↓reduceIte, Nat.sub_zero]

/-! ## Sep -/

/-- A sep at `c` in the frame `U × V`: the ends on different sides with at
least one column between each end and the cut line, parts of aspect at most
3, and (odd box) or (even parts). -/
def SepOK (U V : ℕ) (s t : Cell) (c : ℕ) : Prop :=
  ((s.1 + 2 ≤ c ∧ c + 1 ≤ t.1) ∨ (t.1 + 2 ≤ c ∧ c + 1 ≤ s.1)) ∧
  ShapeOK ⟨0, 0, c, V⟩ ∧ ShapeOK ⟨c, 0, U - c, V⟩ ∧
  ((U % 2 = 1 ∧ V % 2 = 1) ∨ c % 2 = 0 ∨ V % 2 = 0)

/-- The junction row of a sep: 0 in an odd box, else the row of 0, 1 whose
cell left of the cut has the colour of the end right of the cut. -/
def sepJ (U V : ℕ) (s t : Cell) (c : ℕ) : ℕ :=
  if U * V % 2 = 1 then 0
  else if col (c - 1, 0) = col (if s.1 < c then t else s) then 0 else 1

theorem sepJ_le {U V : ℕ} {s t : Cell} {c : ℕ} : sepJ U V s t c ≤ 1 := by
  unfold sepJ; split_ifs <;> omega

theorem sepJ_odd {U V : ℕ} {s t : Cell} {c : ℕ} (h : U % 2 = 1 ∧ V % 2 = 1) :
    sepJ U V s t c = 0 := by
  unfold sepJ; simp [mul_mod_two_eq_one.2 h]

theorem sepJ_col {U V : ℕ} {s t : Cell} {c : ℕ} (h : ¬ (U % 2 = 1 ∧ V % 2 = 1)) :
    (c - 1 + sepJ U V s t c) % 2 = col (if s.1 < c then t else s) := by
  unfold sepJ
  have hn : ¬ U * V % 2 = 1 := fun hh => h (mul_mod_two_eq_one.1 hh)
  simp only [hn, ↓reduceIte]
  generalize (if s.1 < c then t else s) = q
  split_ifs with h2
  · unfold col at h2 ⊢; simp only at h2; omega
  · unfold col at h2 ⊢; simp only at h2; omega

theorem compat_box {x0 y0 w h ax ay : ℕ} {b : Cell}
    (h1 : w % 2 = 1 → h % 2 = 1 → (ax + ay) % 2 = (x0 + y0) % 2 ∧ (b.1 + b.2) % 2 = (x0 + y0) % 2)
    (h2 : (w % 2 = 0 ∨ h % 2 = 0) → (ax + ay) % 2 ≠ (b.1 + b.2) % 2) :
    Compat ⟨x0, y0, w, h⟩ (ax, ay) b :=
  ⟨fun hh => h1 hh.1 hh.2, fun hh => h2 (by
    have hh' : ¬ (w % 2 = 1 ∧ h % 2 = 1) := hh
    omega)⟩

theorem tSep_of_ok {U V : ℕ} {s t : Cell} {c : ℕ} (hs : (boxO U V).mem s) (ht : (boxO U V).mem t)
    (hc : Compat (boxO U V) s t) (h : SepOK U V s t c) : (tSep U V s t c (sepJ U V s t c)).isSome := by
  obtain ⟨hside, hL, hR, hpar⟩ := h
  have hL' := hL
  have hR' := hR
  simp only [ShapeOK, boxO, Box.mem] at hL hR hs ht
  have hc1 : U % 2 = 1 ∧ V % 2 = 1 → (s.1 + s.2) % 2 = 0 ∧ (t.1 + t.2) % 2 = 0 := hc.1
  have hc2 : ¬ (U % 2 = 1 ∧ V % 2 = 1) → (s.1 + s.2) % 2 ≠ (t.1 + t.2) % 2 := hc.2
  have hj1 := sepJ_le (U := U) (V := V) (s := s) (t := t) (c := c)
  have hjo := sepJ_odd (U := U) (V := V) (s := s) (t := t) (c := c)
  have hjc := sepJ_col (U := U) (V := V) (s := s) (t := t) (c := c)
  generalize sepJ U V s t c = j at hj1 hjo hjc ⊢
  rcases hside with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hsc : s.1 < c := by omega
    simp only [hsc, ↓reduceIte] at hjc
    unfold col at hjc
    refine tSep_ok_l hsc (by omega)
      ⟨hL', by simp only [Box.mem]; omega, fun e => ?_, ?_, ⟨(true, false), ?_⟩⟩
      ⟨hR', by simp only [Box.mem]; omega, fun e => ?_, ?_, ⟨(false, false), ?_⟩⟩
    · have := congrArg Prod.fst e; simp only at this; omega
    · refine compat_box (fun e1 e2 => ⟨?_, ?_⟩) (fun e1 => ?_) <;> omega
    · simp only [NearC, Box.mem, Bool.cond_true, Bool.cond_false]; omega
    · have := congrArg Prod.fst e; simp only at this; omega
    · refine compat_box (fun e1 e2 => ⟨?_, ?_⟩) (fun e1 => ?_) <;> omega
    · simp only [NearC, Box.mem, Bool.cond_false]; omega
  · have hsc : ¬ s.1 < c := by omega
    simp only [hsc, ↓reduceIte] at hjc
    unfold col at hjc
    refine tSep_ok_r (by omega) (by omega)
      ⟨hR', by simp only [Box.mem]; omega, fun e => ?_, ?_, ⟨(false, false), ?_⟩⟩
      ⟨hL', by simp only [Box.mem]; omega, fun e => ?_, ?_, ⟨(true, false), ?_⟩⟩
    · have := congrArg Prod.fst e; simp only at this; omega
    · refine compat_box (fun e1 e2 => ⟨?_, ?_⟩) (fun e1 => ?_) <;> omega
    · simp only [NearC, Box.mem, Bool.cond_false]; omega
    · have := congrArg Prod.fst e; simp only at this; omega
    · refine compat_box (fun e1 e2 => ⟨?_, ?_⟩) (fun e1 => ?_) <;> omega
    · simp only [NearC, Box.mem, Bool.cond_true, Bool.cond_false]; omega

/-! ## Zoom -/

theorem evenB_of_left {x0 y0 w h : ℕ} (hw : w % 2 = 0) : evenB ⟨x0, y0, w, h⟩ :=
  even_iff.2 (fun hh => by simp only at hh; omega)

theorem evenB_of_right {x0 y0 w h : ℕ} (hh : h % 2 = 0) : evenB ⟨x0, y0, w, h⟩ :=
  even_iff.2 (fun e => by simp only at e; omega)

theorem not_evenB {x0 y0 w h : ℕ} (hw : w % 2 = 1) (hh : h % 2 = 1) : ¬ evenB ⟨x0, y0, w, h⟩ :=
  fun e => even_iff.1 e ⟨hw, hh⟩

theorem shapeOK_of_sh {x0 y0 w h : ℕ} (hs : Sh w h) : ShapeOK ⟨x0, y0, w, h⟩ := hs

/-- Colour facts of compatible ends of `boxO U V`. -/
theorem compatO_odd {U V : ℕ} {s t : Cell} (hc : Compat (boxO U V) s t) (h : U % 2 = 1 ∧ V % 2 = 1) :
    col s = 0 ∧ col t = 0 := hc.1 h

theorem compatO_eq {U V : ℕ} {s t : Cell} (hc : Compat (boxO U V) s t) (h : col s = col t) :
    U % 2 = 1 ∧ V % 2 = 1 := by
  by_contra hh; exact hc.2 hh h

/-- A zoom with split `false` and `c` even returns a path when its size
conditions hold, the ends are at least two cells inside the quadrant, and
one end is not within distance 1 of `(0,0)`. -/
theorem zoom0_valid {n U V c r sx sy tx ty : ℕ}
    (hs : sx + 2 ≤ c ∧ sy + 2 ≤ r) (ht : tx + 2 ≤ c ∧ ty + 2 ≤ r) (hce : c % 2 = 0)
    (hZ : ZC0 U V c r) (hst : ((sx, sy) : Cell) ≠ (tx, ty)) (hft : 2 ≤ tx + ty)
    (hn : c + r < n) (h44 : ¬ (c = 4 ∧ r = 4)) (hcol : Compat (boxO U V) (sx, sy) (tx, ty)) :
    ∃ a, (tZoom n U V (sx, sy) (tx, ty) c r false a).isSome := by
  obtain ⟨hU, hV', hcr, hR1, hR2⟩ := hZ
  have hcr' := hcr
  unfold Sh at hcr hR1 hR2
  have hne : ¬ (sx = tx ∧ sy = ty) := prod_ne' hst
  apply tZoom_ok0 (by simp only; omega) ?_ hn ?_
  · unfold InvW
    refine ⟨shapeOK_of_sh hcr', evenB_of_left hce, by simp only [boxO, Box.mem]; omega,
      by simp only [boxO, Box.mem]; omega, hst, prod_ne (by omega), prod_ne (by omega),
      prod_ne (by omega), by simp only [wB1, Bool.false_eq_true, ↓reduceIte]; exact prod_ne (by omega),
      prod_ne (by omega), prod_ne (by omega), prod_ne (by omega),
      by simp only [wB1, Bool.false_eq_true, ↓reduceIte]; exact prod_ne (by omega), ?_, ?_⟩
    · unfold wTrap trapAt Adj; simp only; omega
    · unfold wInf; intro h; exact h44 ⟨h.2.1, h.2.2.1⟩
  · apply zprod0 (by omega) (by omega) (by omega) (by omega) (shapeOK_of_sh ⟨by omega, by omega, by omega, by omega⟩)
      (shapeOK_of_sh ⟨by omega, by omega, by omega, by omega⟩)
    · intro hne'
      have hev : ¬ (U % 2 = 1 ∧ V % 2 = 1) := fun h => hne' ((compatO_odd hcol h).1.trans (compatO_odd hcol h).2.symm)
      refine ⟨even_iff.2 (fun e => by simp only at e; omega), evenB_of_left hce⟩
    · intro heq
      have hodd := compatO_eq hcol heq
      refine ⟨(compatO_odd hcol hodd).1, ⟨fun e => absurd e (not_evenB (by omega) hodd.2),
        fun e => absurd (evenB_of_left hce) e⟩, fun _ => hce, fun e => absurd (evenB_of_left hce) e⟩

/-- A zoom with split `true` and `r` even: the transposed size conditions. -/
theorem zoom1_valid {n U V c r sx sy tx ty : ℕ}
    (hs : sx + 2 ≤ c ∧ sy + 2 ≤ r) (ht : tx + 2 ≤ c ∧ ty + 2 ≤ r) (hre : r % 2 = 0)
    (hZ : ZC0 V U r c) (hst : ((sx, sy) : Cell) ≠ (tx, ty)) (hft : 2 ≤ tx + ty)
    (hn : c + r < n) (h44 : ¬ (c = 4 ∧ r = 4)) (hcol : Compat (boxO U V) (sx, sy) (tx, ty)) :
    ∃ a, (tZoom n U V (sx, sy) (tx, ty) c r true a).isSome := by
  obtain ⟨hV', hU, hrc, hR1, hR2⟩ := hZ
  unfold Sh at hrc hR1 hR2
  have hne : ¬ (sx = tx ∧ sy = ty) := prod_ne' hst
  apply tZoom_ok1 (by simp only; omega) ?_ hn ?_
  · unfold InvW
    refine ⟨shapeOK_of_sh ⟨by omega, by omega, by omega, by omega⟩, evenB_of_right hre,
      by simp only [boxO, Box.mem]; omega,
      by simp only [boxO, Box.mem]; omega, hst, prod_ne (by omega), prod_ne (by omega),
      prod_ne (by omega), by simp only [wB1, Bool.false_eq_true, ↓reduceIte]; exact prod_ne (by omega),
      prod_ne (by omega), prod_ne (by omega), prod_ne (by omega),
      by simp only [wB1, Bool.false_eq_true, ↓reduceIte]; exact prod_ne (by omega), ?_, ?_⟩
    · unfold wTrap trapAt Adj; simp only; omega
    · unfold wInf; intro h; exact h44 ⟨h.2.1, h.2.2.1⟩
  · apply zprod1 (by omega) (by omega) (by omega) (by omega) (shapeOK_of_sh ⟨by omega, by omega, by omega, by omega⟩)
      (shapeOK_of_sh ⟨by omega, by omega, by omega, by omega⟩)
    · intro hne'
      have hev : ¬ (U % 2 = 1 ∧ V % 2 = 1) := fun h => hne' ((compatO_odd hcol h).1.trans (compatO_odd hcol h).2.symm)
      refine ⟨even_iff.2 (fun e => by simp only at e; omega), evenB_of_right hre⟩
    · intro heq
      have hodd := compatO_eq hcol heq
      refine ⟨(compatO_odd hcol hodd).1, ⟨fun e => absurd e (not_evenB hodd.1 (by omega)),
        fun e => absurd (evenB_of_right hre) e⟩, fun _ => hre, fun e => absurd (evenB_of_right hre) e⟩

/-! ## U-turn -/

theorem col_c0 (c : ℕ) : col ((c, 0) : Cell) ≠ col (c, 1) := by unfold col; simp only; omega
theorem col_cV (c V : ℕ) (hV : 2 ≤ V) : col ((c, V - 1) : Cell) ≠ col (c, V - 2) := by
  unfold col; simp only; omega

/-- The parts of a U-turn with lower end `e0` and upper end `e1`. -/
theorem uturn_parts {U V c r x0 y0 x1 y1 : ℕ} {a : Bool}
    (hcV : Sh c V) (hB0 : Sh (U - c) r) (hB1 : Sh (U - c) (V - r))
    (h0 : c ≤ x0 ∧ x0 < U ∧ y0 < r) (h1 : c ≤ x1 ∧ x1 < U ∧ r ≤ y1 ∧ y1 < V)
    (hp0 : ¬ (x0 = c ∧ y0 ≤ 1)) (hp1 : ¬ (x1 = c ∧ V ≤ y1 + 2))
    (hodd : U % 2 = 1 ∧ V % 2 = 1 → c % 2 = 0 ∧ r % 2 = 0 ∧ a = false ∧
      col (x0, y0) = 0 ∧ col (x1, y1) = 0)
    (hev : ¬ (U % 2 = 1 ∧ V % 2 = 1) → (U - c) % 2 = 0 ∧ U * V % 2 = 0 ∧
      col (x0, y0) = (if a then 1 else 0) ∧ col (x0, y0) ≠ col (x1, y1)) :
    Inv1 ⟨0, 0, c, V⟩ (uK0 c a) (uK1 V c a) ∧ InvS ⟨c, 0, U - c, r⟩ (uM0 c a) (x0, y0) ∧
      InvS ⟨c, r, U - c, V - r⟩ (uM1 V c a) (x1, y1) := by
  unfold Sh at hcV hB0 hB1
  -- the left part and the lower right part are even
  have hRs : evenB ⟨0, 0, c, V⟩ := by
    by_cases ho : U % 2 = 1 ∧ V % 2 = 1
    · exact evenB_of_left (hodd ho).1
    · have he := hev ho
      exact even_iff.2 (fun e => by
        simp only at e
        have := mul_mod_two_eq_one.1 (show U * V % 2 = 1 from by
          rw [Nat.mul_mod]; rw [show U % 2 = 1 by omega, e.2]) 
        omega)
  have hB0e : evenB ⟨c, 0, U - c, r⟩ := by
    by_cases ho : U % 2 = 1 ∧ V % 2 = 1
    · exact evenB_of_right (hodd ho).2.1
    · exact evenB_of_left (hev ho).1
  -- colours of the cells
  have cm0 : col (uM0 c a) = if a then 0 else 1 := pickC_col (col_c0 c) (by split_ifs <;> omega)
  have em0 : uM0 c a = (c, 0) ∨ uM0 c a = (c, 1) := pickC_cases
  have ek0 : uK0 c a = (c - 1, (uM0 c a).2) := rfl
  have ck0 : col (uK0 c a) = 1 - col (uM0 c a) := by
    rw [ek0]; rcases em0 with e | e <;> rw [e] <;> unfold col <;> simp only <;> omega
  have ck1 : col (uK1 V c a) = 1 - col (uK0 c a) := by
    unfold uK1; simp only [hRs, ↓reduceIte]; exact pickC_col (col_cV _ _ (by omega)) (by have := col_lt (uK0 c a); omega)
  have ek1 : uK1 V c a = (c - 1, V - 1) ∨ uK1 V c a = (c - 1, V - 2) := pickC_cases
  have em1 : uM1 V c a = (c, (uK1 V c a).2) := rfl
  have cm1 : col (uM1 V c a) = 1 - col (uK1 V c a) := by
    rw [em1]; rcases ek1 with e | e <;> rw [e] <;> unfold col <;> simp only <;> omega
  have c0lt := col_lt (uM0 c a)
  refine ⟨⟨shapeOK_of_sh ⟨hcV.1, hcV.2.1, hcV.2.2.1, hcV.2.2.2⟩, compat_even hRs (by omega),
      (true, false), (true, true), by decide, ?_, ?_⟩,
    ⟨shapeOK_of_sh ⟨hB0.1, hB0.2.1, hB0.2.2.1, hB0.2.2.2⟩, by simp only [Box.mem]; omega, ?_,
      ?_, (false, false), ?_⟩,
    ⟨shapeOK_of_sh ⟨hB1.1, hB1.2.1, hB1.2.2.1, hB1.2.2.2⟩, by simp only [Box.mem]; omega, ?_,
      ?_, (false, true), ?_⟩⟩
  · rw [ek0]; rcases em0 with e | e <;> rw [e] <;> simp only [NearC, Box.mem, Bool.cond_true, Bool.cond_false] <;> omega
  · rcases ek1 with e | e <;> rw [e] <;> simp only [NearC, Box.mem, Bool.cond_true] <;> omega
  · rcases em0 with e | e <;> rw [e] <;> exact prod_ne (by omega)
  · apply compat_even hB0e
    by_cases ho : U % 2 = 1 ∧ V % 2 = 1
    · obtain ⟨-, -, ha, hc0, -⟩ := hodd ho
      rw [cm0, ha, hc0]; simp
    · obtain ⟨-, -, ha, -⟩ := hev ho
      rw [cm0, ha]; cases a <;> simp
  · rcases em0 with e | e <;> rw [e] <;> simp only [NearC, Box.mem, Bool.cond_false] <;> omega
  · rw [em1]; rcases ek1 with e | e <;> rw [e] <;> exact prod_ne (by omega)
  · by_cases ho : U % 2 = 1 ∧ V % 2 = 1
    · obtain ⟨hc2, hr2, ha, -, hc1⟩ := hodd ho
      refine ⟨fun _ => ⟨?_, ?_⟩, fun hh => absurd ⟨(show (U - c) % 2 = 1 by omega),
        (show (V - r) % 2 = 1 by omega)⟩ hh⟩
      · show col (uM1 V c a) = (c + r) % 2
        rw [cm1, ck1, ck0, cm0, ha]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
      · show col (x1, y1) = (c + r) % 2
        rw [hc1]; omega
    · obtain ⟨hUc, -, ha, hne⟩ := hev ho
      apply compat_even (evenB_of_left hUc)
      rw [cm1, ck1, ck0]
      have := col_lt ((x1, y1) : Cell)
      rw [cm0]; rw [ha] at hne; cases a <;> simp only [Bool.false_eq_true, ↓reduceIte] at hne ⊢ <;> omega
  · rw [em1]; rcases ek1 with e | e <;> rw [e] <;> simp only [NearC, Box.mem, Bool.cond_true, Bool.cond_false] <;> omega

/-- A U-turn returns a path when its size conditions hold, the cut and the
row have the right parity, no end is on a port, and the bit is the colour
of the lower end (even box) or `false` (odd box). -/
theorem uturn_valid {U V c r sx sy tx ty : ℕ} {a : Bool}
    (hcV : Sh c V) (hB0 : Sh (U - c) r) (hB1 : Sh (U - c) (V - r))
    (hs : c ≤ sx ∧ sx < U ∧ sy < V) (ht : c ≤ tx ∧ tx < U ∧ ty < V)
    (hr : (sy < r ∧ r ≤ ty) ∨ (ty < r ∧ r ≤ sy))
    (hps : ¬ (sx = c ∧ (sy ≤ 1 ∨ V ≤ sy + 2))) (hpt : ¬ (tx = c ∧ (ty ≤ 1 ∨ V ≤ ty + 2)))
    (hodd : U % 2 = 1 ∧ V % 2 = 1 → c % 2 = 0 ∧ r % 2 = 0 ∧ a = false)
    (hev : ¬ (U % 2 = 1 ∧ V % 2 = 1) → (U - c) % 2 = 0 ∧
      col (if sy < r then ((sx, sy) : Cell) else (tx, ty)) = (if a then 1 else 0))
    (hcol : Compat (boxO U V) (sx, sy) (tx, ty)) :
    (tUturn U V (sx, sy) (tx, ty) c r a).isSome := by
  have hodd' : U % 2 = 1 ∧ V % 2 = 1 → col ((sx, sy) : Cell) = 0 ∧ col ((tx, ty) : Cell) = 0 :=
    compatO_odd hcol
  have hne : ¬ (U % 2 = 1 ∧ V % 2 = 1) → col ((sx, sy) : Cell) ≠ col (tx, ty) := hcol.2
  have hUV : ¬ (U % 2 = 1 ∧ V % 2 = 1) → U * V % 2 = 0 := fun h => even_iff.2 h
  rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨p1, p2, p3⟩ := uturn_parts (a := a) hcV hB0 hB1 ⟨hs.1, hs.2.1, h1⟩ ⟨ht.1, ht.2.1, h2, ht.2.2⟩
      (by omega) (by omega)
      (fun h => ⟨(hodd h).1, (hodd h).2.1, (hodd h).2.2, (hodd' h).1, (hodd' h).2⟩)
      (fun h => ⟨(hev h).1, hUV h, by have := (hev h).2; simpa only [h1, ↓reduceIte] using this, hne h⟩)
    exact tUturn_ok_lo ⟨hs.1, ht.1⟩ p1 h1 h2 p2 p3
  · have h1' : ¬ sy < r := by omega
    obtain ⟨p1, p2, p3⟩ := uturn_parts (a := a) hcV hB0 hB1 ⟨ht.1, ht.2.1, h1⟩ ⟨hs.1, hs.2.1, h2, hs.2.2⟩
      (by omega) (by omega)
      (fun h => ⟨(hodd h).1, (hodd h).2.1, (hodd h).2.2, (hodd' h).2, (hodd' h).1⟩)
      (fun h => ⟨(hev h).1, hUV h, by have := (hev h).2; simpa only [h1', ↓reduceIte] using this,
        fun e => hne h e.symm⟩)
    exact tUturn_ok_hi ⟨hs.1, ht.1⟩ p1 h1 h2 p3 p2

end StGilbert.Two
