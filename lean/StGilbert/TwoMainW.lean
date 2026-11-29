/-
SPDX-License-Identifier: CC0-1.0
Dedicated to the public domain under CC0 1.0 Universal.
-/
import StGilbert.TwoFinAll
import StGilbert.TwoExist
import StGilbert.TwoComplete

/-!
# Both ends interior: completeness of the W jobs

`wGo_complete`: for every `InvW` job (both layouts, any box with sides at
least 4 and aspect at most 3) and fuel above `U + V`, some ports give a
result. Large boxes (both sides at least 10) have a valid step
(`wWitness`); small boxes are covered by the kernel-checked facts of
`TwoFinAll`. The first valid step `wPlan` chooses is run with ports from
the step lemmas of `TwoComplete`.
-/

namespace StGilbert.Two

/-! ## Small shapes -/

/-- The small shapes of the kernel checks, as a Boolean test. -/
def smallShapeOK (lp : Bool) (U V : ℕ) : Bool :=
  (decide (zLeaf U V) && leafShapes.contains (lp, U, V)) ||
    (!decide (zLeaf U V) && ruleShapes.contains (lp, U, V))

def smallRowsOK (lp : Bool) (U V : ℕ) : Bool :=
  rowShapes.contains (lp, U, V) || (shapeRows lp U V).isEmpty

set_option maxRecDepth 100000 in
theorem small_shapes_all : ((List.range 28).all fun U => (List.range 28).all fun V =>
    [false, true].all fun lp =>
      !(decide (4 ≤ U ∧ 4 ≤ V ∧ U ≤ 3 * V ∧ V ≤ 3 * U ∧ U * V % 2 = 0 ∧ min U V ≤ 9)) ||
        (smallShapeOK lp U V && smallRowsOK lp U V)) = true := by decide +kernel

theorem small_shape {lp : Bool} {U V : ℕ} (hsh : ShapeOK (boxO U V)) (hev : evenB (boxO U V))
    (hsm : wSmall U V) : smallShapeOK lp U V = true ∧ smallRowsOK lp U V = true := by
  simp only [ShapeOK, evenB, boxO, wSmall] at hsh hev hsm
  have hU : U < 28 := by omega
  have hV : V < 28 := by omega
  have h := small_shapes_all
  simp only [List.all_eq_true, List.mem_range] at h
  have h2 := h U hU V hV lp (by cases lp <;> simp)
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, Bool.and_eq_true] at h2
  rcases h2 with h2 | h2
  · exact absurd ⟨hsh.1, hsh.2.1, hsh.2.2.1, hsh.2.2.2, hev, hsm.1⟩ h2
  · exact h2

/-! ## Rows from the checks -/

/-- The rows of a small shape pass their checks. -/
theorem rows_ok_of_small {lp : Bool} {U V : ℕ} (hr : smallRowsOK lp U V = true) :
    (shapeRows lp U V).all (rowOK lp U V) = true := by
  unfold smallRowsOK at hr
  simp only [Bool.or_eq_true, List.contains_iff_mem] at hr
  rcases hr with hr | hr
  · exact (List.all_eq_true.1 rowShapes_ok) _ hr
  · rw [List.isEmpty_iff.1 hr]; rfl

/-- The two ends in the order of `key5`. -/
def sortE (s t : Cell) : Cell × Cell := if key5 t s < key5 s t then (t, s) else (s, t)

theorem key5_lt_of_ne {a b : Cell} (h : a ≠ b) (ha1 : a.1 < 32) (ha2 : a.2 < 32) (hb1 : b.1 < 32)
    (hb2 : b.2 < 32) : key5 a b < key5 b a ∨ key5 b a < key5 a b := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  simp only [key5, ne_eq, Prod.mk.injEq] at *
  omega

/-- A stored row for the sorted ends gives a result of `wCan` for the
row's ports. -/
theorem wCan_of_row {goW : Bool → ℕ → ℕ → Cell → Cell → Cell → Cell → Option ZRes}
    {lp : Bool} {U V : ℕ} {s t : Cell} {e : ℕ × ℕ × Bool × ℕ × ℕ × ℕ}
    (hi : InvW lp U V s t) (hsm : wSmall U V) (hr : smallRowsOK lp U V = true)
    (he : wRow lp U V (sortE s t).1 (sortE s t).2 = some e) :
    ∃ pa pb, IsPA U pa ∧ IsPB lp V pb ∧ (wCan goW lp U V s t pa pb).isSome := by
  have hsh := hi.1
  have hs := hi.2.2.1
  have ht := hi.2.2.2.1
  simp only [ShapeOK, boxO, Box.mem, wSmall] at hsh hs ht hsm
  have h32 : U < 28 ∧ V < 28 := by omega
  refine ⟨(rowPorts lp U V e).1, (rowPorts lp U V e).2, ?_, ?_, ?_⟩
  · unfold rowPorts IsPA; split_ifs <;> simp
  · unfold rowPorts IsPB; split_ifs <;> simp
  have hall := rows_ok_of_small hr
  have htab : (wTabT lp U V s t (rowPorts lp U V e).1 (rowPorts lp U V e).2).isSome := by
    unfold wTabT
    unfold sortE at he
    split_ifs at he ⊢ with hk
    · dsimp only at he
      have := wTab1_of_rows hall he (by omega) (by omega) (by omega) (by omega)
      simpa using this
    · dsimp only at he
      exact wTab1_of_rows hall he (by omega) (by omega) (by omega) (by omega)
  unfold wCan
  have hg : wGuard lp U V s t (rowPorts lp U V e).1 (rowPorts lp U V e).2 := by
    refine ⟨by simp only [boxO, Box.mem]; omega, by simp only [boxO, Box.mem]; omega, ?_, ?_⟩
    · unfold rowPorts; split_ifs <;> simp
    · unfold rowPorts; split_ifs <;> simp
  have hsm' : wSmall U V := by unfold wSmall; omega
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 htab
  simp [hg, hsm', hz]

/-- With a valid plan and ports for which its step runs, `wCan` gives a
result (the table, if it answers, or the step). -/
theorem wCan_of_plan {goW : Bool → ℕ → ℕ → Cell → Cell → Cell → Cell → Option ZRes}
    {lp : Bool} {U V : ℕ} {s t pa pb : Cell} {w : WStep}
    (hi : InvW lp U V s t) (hleaf : ¬ zLeaf U V) (hw : wPlan lp U V s t = some w)
    (hpa : IsPA U pa) (hpb : IsPB lp V pb) (hrun : (wRun goW lp U V s t pa pb w).isSome) :
    (wCan goW lp U V s t pa pb).isSome := by
  have hs := hi.2.2.1
  have ht := hi.2.2.2.1
  have hg : wGuard lp U V s t pa pb := ⟨hs, ht, hpa, hpb⟩
  unfold wCan
  simp only [hg, not_true_eq_false, ↓reduceIte]
  split
  · rfl
  · simp only [hleaf, ↓reduceIte, hw]
    exact hrun

/-! ## The induction -/

section Ind
variable {goW : Bool → ℕ → ℕ → Cell → Cell → Cell → Cell → Option ZRes}

/-- A valid step runs for some ports when every smaller `InvW` job has
ports with a result. -/
theorem wRun_ok {lp : Bool} {U V : ℕ} {s t : Cell} {w : WStep}
    (IH : ∀ lp' U' V' s' t', U' + V' < U + V → InvW lp' U' V' s' t' → WOK goW lp' U' V' s' t')
    (hv : wValid lp U V s t w) (hi : InvW lp U V s t) :
    ∃ pa pb, IsPA U pa ∧ IsPB lp V pb ∧ (wRun goW lp U V s t pa pb w).isSome := by
  cases w with
  | sepx c => exact sepx_ok hv hi
  | sepy r => exact sepy_ok hv hi
  | peelx c =>
    have hv' := hv
    simp only [wValid, ShapeOK] at hv'
    by_cases hsc : c ≤ s.1
    · exact peelxR_ok hv hsc hi (IH _ _ _ _ _ (by omega) (peelxR_child hv hsc hi))
    · exact peelxL_ok hv hsc hi (IH _ _ _ _ _ (by omega) (peelxL_child hv hsc hi))
  | peely r =>
    have hv' := hv
    simp only [wValid, ShapeOK] at hv'
    by_cases hsr : r ≤ s.2
    · refine peelyT_ok hv hsr hi (IH _ _ _ _ _ ?_ ?_)
      · cases lp <;> simp only [fU, fV, Bool.not_false, Bool.not_true, ↓reduceIte,
          Bool.false_eq_true] <;> omega
      · obtain ⟨sx, sy⟩ := s
        obtain ⟨tx, ty⟩ := t
        cases lp
        · simpa only [Bool.not_false, ffr, fU, fV, cond, ↓reduceIte, Nat.sub_zero, Nat.zero_add]
            using peelyT_childO hv hsr hi
        · have hb := hi.2.2.1
          have hb2 := hi.2.2.2.1
          simp only [boxO, Box.mem] at hb hb2
          have e1 : 0 + U - (sx + 1) = U - 1 - sx := by omega
          have e2 : r + (V - r) - (sy + 1) = V - 1 - sy := by simp only at hsr; omega
          have e3 : 0 + U - (tx + 1) = U - 1 - tx := by omega
          have e4 : r + (V - r) - (ty + 1) = V - 1 - ty := by
            have := (show r ≤ ty from by
              simp only [wValid] at hv; exact hv.1.1 hsr)
            omega
          simpa only [Bool.not_true, ffr, fU, fV, cond, Bool.false_eq_true, ↓reduceIte, e1, e2, e3, e4]
            using peelyT_childP hv hsr hi
    · exact peelyB_ok hv hsr hi (IH _ _ _ _ _ (by omega) (peelyB_child hv hsr hi))

end Ind

/-- A valid step exists: the first valid step runs for some ports. -/
theorem plan_case {n : ℕ} {lp : Bool} {U V : ℕ} {s t : Cell}
    (IH : ∀ lp' U' V' s' t', U' + V' < U + V → InvW lp' U' V' s' t' → WOK (wGo n) lp' U' V' s' t')
    (hi : InvW lp U V s t) (hleaf : ¬ zLeaf U V) (hex : ∃ w ∈ wCands U V, wValid lp U V s t w) :
    ∃ pa pb, IsPA U pa ∧ IsPB lp V pb ∧ (wCan (wGo n) lp U V s t pa pb).isSome := by
  obtain ⟨w0, hw0, hv0⟩ := hex
  have hsome : (wPlan lp U V s t).isSome := by
    unfold wPlan; exact List.find?_isSome.2 ⟨w0, mem_wCandsOrd.2 hw0, by simpa using hv0⟩
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hsome
  have hv : wValid lp U V s t w := by
    have hw' := hw
    unfold wPlan at hw'
    have := List.find?_some hw'
    simpa using this
  obtain ⟨pa, pb, hpa, hpb, hrun⟩ := wRun_ok IH hv hi
  exact ⟨pa, pb, hpa, hpb, wCan_of_plan hi hleaf hw hpa hpb hrun⟩

/-- Every `InvW` job has ports for which `wGo n` returns a result, once the
fuel `n` exceeds `U + V`. -/
theorem wGo_complete : ∀ n lp U V s t, U + V < n → InvW lp U V s t → WOK (wGo n) lp U V s t := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _ h; omega
  | succ n ih =>
    intro lp U V s t hn hi
    have IH : ∀ lp' U' V' s' t', U' + V' < U + V → InvW lp' U' V' s' t' →
        WOK (wGo n) lp' U' V' s' t' :=
      fun lp' U' V' s' t' h h' => ih lp' U' V' s' t' (by omega) h'
    have hsh := hi.1
    have hev := hi.2.1
    simp only [WOK, wGo]
    by_cases hsm : wSmall U V
    · obtain ⟨hshape, hrows⟩ := small_shape (lp := lp) hsh hev hsm
      by_cases hrow : (wRow lp U V (sortE s t).1 (sortE s t).2).isSome
      · obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 hrow
        exact wCan_of_row hi hsm hrows he
      · have hs := hi.2.2.1
        have ht := hi.2.2.2.1
        simp only [ShapeOK, boxO, Box.mem, wSmall] at hsh hs ht hsm
        have hord : InvW lp U V (sortE s t).1 (sortE s t).2 ∧
            key5 (sortE s t).1 (sortE s t).2 < key5 (sortE s t).2 (sortE s t).1 := by
          have hk := key5_lt_of_ne hi.2.2.2.2.1 (by omega) (by omega) (by omega) (by omega)
          unfold sortE
          split_ifs with h
          · exact ⟨InvW_symm hi, h⟩
          · dsimp only; exact ⟨hi, by omega⟩
        unfold smallShapeOK at hshape
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
          decide_eq_false_iff_not, List.contains_iff_mem] at hshape
        rcases hshape with ⟨hl, hmem⟩ | ⟨hl, hmem⟩
        · exact absurd (row_of_leafKeys ((List.all_eq_true.1 leafShapes_ok) _ hmem) hord.2 hord.1) hrow
        · have hcol := (List.all_eq_true.1 ruleShapes_ok) _ hmem
          simp only [List.all_eq_true, List.mem_range] at hcol
          have ha := hord.1.2.2.1
          have hb := hord.1.2.2.2.1
          simp only [boxO, Box.mem] at ha hb
          have hc := hcol (sortE s t).1.1 (by omega)
          unfold rulesColOK at hc
          simp only [List.all_eq_true, List.mem_range] at hc
          have hc2 := hc (sortE s t).1.2 (by omega) (sortE s t).2
            (mem_cellsK (by simp only [boxO, Box.mem]; omega))
          simp only [hord.2, hord.1, decide_true, Bool.and_true, Bool.not_true, Bool.false_or,
            Bool.or_eq_true] at hc2
          rcases hc2 with hp | hany
          · -- a valid step for the sorted ends, hence for the ends
            unfold wPlanOK at hp
            obtain ⟨w, hw, hv⟩ := List.any_eq_true.1 hp
            have hv' : wValid lp U V s t w := by
              have hv1 : wValid lp U V (sortE s t).1 (sortE s t).2 w := by simpa using hv
              unfold sortE at hv1
              split_ifs at hv1
              · exact wValid_symm hv1
              · exact hv1
            exact plan_case IH hi hl ⟨w, hw, hv'⟩
          · exfalso
            apply hrow
            rw [wRow_eq, List.lookup_isSome_iff]
            obtain ⟨r, hr, hk⟩ := List.any_eq_true.1 hany
            exact ⟨r, hr, by simp only [beq_iff_eq] at hk ⊢; exact hk.symm⟩
    · simp only [ShapeOK, boxO] at hsh
      have hU : 10 ≤ U := by unfold wSmall at hsm; omega
      have hV : 10 ≤ V := by unfold wSmall at hsm; omega
      have hleaf : ¬ zLeaf U V := by unfold zLeaf; omega
      exact plan_case IH hi hleaf (wWitness hU hV hi)

end StGilbert.Two
