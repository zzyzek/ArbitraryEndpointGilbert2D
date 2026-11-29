/-
SPDX-License-Identifier: CC0-1.0
Dedicated to the public domain under CC0 1.0 Universal.
-/
import StGilbert.DilOne
import StGilbert.RunsTwo

/-!
# Dilation of the both-interior construction (Euclidean)

Bounds (`d2sq(ends) ≤ C · |S|`):

* W results (`wGo_dil`): first path (from `s` to a port) suffix bound 28 and
  segment bound 45; second path (from a port to `t`) prefix bound 28 and
  segment bound 45. Stored covers lie in boxes with `min ≤ 9, max ≤ 27`
  (`8² + 26² = 740 ≤ 28²`, hence `SegB 28` directly).
* T paths (`tCan_dil`, on boxes with aspect at most 9/4): segment bound 56.
-/

namespace StGilbert.Two

theorem junction {P Q : List Cell} (h : (P ++ Q).IsChain Adj) (hP : P ≠ []) (hQ : Q ≠ []) :
    ∃ u v, P.getLast? = some u ∧ Q.head? = some v ∧ Adj u v := by
  obtain ⟨u, hu⟩ := getLast?_some hP
  obtain ⟨v, hv⟩ := head?_some hQ
  exact ⟨u, v, hu, hv, (List.isChain_append.1 h).2.2 u (by simp [hu]) v (by simp [hv])⟩

/-- First W paths. -/
def DW1 (P : List Cell) : Prop := SufB 28 P ∧ SegB 45 P

/-- Second W paths. -/
def DW2 (P : List Cell) : Prop := PreB 28 P ∧ SegB 45 P

theorem DW1.map {f : Cell → Cell} {P : List Cell} (h : DW1 P)
    (hf : ∀ x ∈ P, ∀ y ∈ P, d2sq (f x) (f y) = d2sq x y) : DW1 (P.map f) :=
  ⟨h.1.map hf, h.2.map hf⟩

theorem DW2.map {f : Cell → Cell} {P : List Cell} (h : DW2 P)
    (hf : ∀ x ∈ P, ∀ y ∈ P, d2sq (f x) (f y) = d2sq x y) : DW2 (P.map f) :=
  ⟨h.1.map hf, h.2.map hf⟩

def GoodWD (goW : Bool → ℕ → ℕ → Cell → Cell → Cell → Cell → Option ZRes) : Prop :=
  ∀ lp U V s t pa pb z, goW lp U V s t pa pb = some z → DW1 z.1 ∧ DW2 z.2.1

theorem dw1_xc_box {A F : List Cell} (hA : DW1 A) (hF : Corner F) (hch : (A ++ F).IsChain Adj)
    (hAne : A ≠ []) (hbox : ∀ x ∈ A ++ F, ∀ y ∈ A ++ F, d2sq x y ≤ 28 * F.length) :
    DW1 (A ++ F) := by
  obtain ⟨u, v, hu, hv, huv⟩ := junction hch hAne hF.ne
  exact ⟨suf_box_long (hF.suf.mono (by norm_num)) hbox,
    seg_join hA.2 (hF.seg.mono (by norm_num)) hA.1 hF.pre hch hu hv huv (by omega)⟩

theorem dw2_cx_box {F B : List Cell} (hF : Corner F) (hB : DW2 B) (hch : (F ++ B).IsChain Adj)
    (hBne : B ≠ []) (hbox : ∀ x ∈ F ++ B, ∀ y ∈ F ++ B, d2sq x y ≤ 28 * F.length) :
    DW2 (F ++ B) := by
  obtain ⟨u, v, hu, hv, huv⟩ := junction hch hF.ne hBne
  exact ⟨pre_box_long (hF.pre.mono (by norm_num)) hbox,
    seg_join (hF.seg.mono (by norm_num)) hB.2 hF.suf hB.1 hch hu hv huv (by omega)⟩

theorem oneJob_dil_true27 {B : Box} {p e : Cell} {P : List Cell} (h : oneJob B p e true = some P) :
    SufB 27 P ∧ SegB 44 P := by
  unfold oneJob at h
  by_cases hc : Compat B p e
  · simp only [hc, ↓reduceIte, Option.map_eq_some_iff] at h
    obtain ⟨P0, h0, rfl⟩ := h
    have d := onePath_dil h0
    exact ⟨d.1.reverse, d.2.reverse⟩
  · simp [hc] at h

theorem oneJob_dil_false27 {B : Box} {p e : Cell} {P : List Cell} (h : oneJob B p e false = some P) :
    PreB 27 P ∧ SegB 44 P := by
  unfold oneJob at h
  by_cases hc : Compat B p e
  · simp only [hc, ↓reduceIte, Option.map_eq_some_iff, Bool.false_eq_true] at h
    obtain ⟨P0, h0, rfl⟩ := h
    exact onePath_dil h0
  · simp [hc] at h

theorem oneJob_dil_true {B : Box} {p e : Cell} {P : List Cell} (h : oneJob B p e true = some P) :
    DW1 P := by
  have d := oneJob_dil_true27 h
  exact ⟨d.1.mono (by norm_num), d.2.mono (by norm_num)⟩

theorem oneJob_dil_false {B : Box} {p e : Cell} {P : List Cell} (h : oneJob B p e false = some P) :
    DW2 P := by
  have d := oneJob_dil_false27 h
  exact ⟨d.1.mono (by norm_num), d.2.mono (by norm_num)⟩

theorem tr_d1 (o : Cell) (p q : Cell) : d1 (tr o p) (tr o q) = d1 p q := by
  unfold d1 dx dy tr; simp only; omega

theorem wSmall_sq {U V : ℕ} (hsm : wSmall U V) : (U - 1) ^ 2 + (V - 1) ^ 2 ≤ 28 ^ 2 := by
  unfold wSmall at hsm
  have m2 := Nat.le_max_left U V
  have m3 := Nat.le_max_right U V
  rcases Nat.le_total U V with e | e
  · have : U ≤ 9 := by rw [Nat.min_eq_left e] at hsm; exact hsm.1
    have : (U - 1) ^ 2 + (V - 1) ^ 2 ≤ 8 ^ 2 + 26 ^ 2 :=
      Nat.add_le_add (Nat.pow_le_pow_left (by omega) 2) (Nat.pow_le_pow_left (by omega) 2)
    omega
  · have : V ≤ 9 := by rw [Nat.min_eq_right e] at hsm; exact hsm.1
    have : (U - 1) ^ 2 + (V - 1) ^ 2 ≤ 26 ^ 2 + 8 ^ 2 :=
      Nat.add_le_add (Nat.pow_le_pow_left (by omega) 2) (Nat.pow_le_pow_left (by omega) 2)
    omega

theorem wTabT_dil {lp : Bool} {U V : ℕ} {s t pa pb : Cell} {z : ZRes} (hsm : wSmall U V)
    (h : wTabT lp U V s t pa pb = some z) : DW1 z.1 ∧ DW2 z.2.1 := by
  have hc := wTabT_sound h
  obtain ⟨-, -, c1, c2, m1, m2⟩ := wcover_facts hc
  have hK := wSmall_sq hsm
  have g1 := segB_box_euclid c1 m1 hK
  have g2 := segB_box_euclid c2 m2 hK
  exact ⟨⟨g1.suf, g1.mono (by norm_num)⟩, ⟨g2.pre, g2.mono (by norm_num)⟩⟩

/-! ## Box ratio inequalities for W and T -/

/-- For `wRun.peelx` (`U ≤ 3c`, `ShapeOK(c, V)`, `ShapeOK(U-c, V)`): `U² + V² ≤ 21 c V`. -/
theorem box_ratio_wpeel {U V c : ℕ} (hU3 : U ≤ 3 * c) (hcU : c ≤ U)
    (h1 : c ≤ 3 * V) (h2 : V ≤ 3 * c) (h3 : U - c ≤ 3 * V) :
    U ^ 2 + V ^ 2 ≤ 21 * (c * V) := by
  have hU6 : U ≤ 6 * V := by omega
  have hU2 : U ^ 2 ≤ 18 * (c * V) := by
    calc U ^ 2 = U * U := by ring
      _ ≤ (3 * c) * (6 * V) := Nat.mul_le_mul hU3 hU6
      _ = 18 * (c * V) := by ring
  have hV2 : V ^ 2 ≤ 3 * (c * V) := by
    calc V ^ 2 = V * V := by ring
      _ ≤ (3 * c) * V := Nat.mul_le_mul_right V h2
      _ = 3 * (c * V) := by ring
  omega

/-- For `tZoom` / `tUturn` on a box with aspect `≤ 9/4` and a full-height piece
of width `w1` satisfying `V ≤ 3 * w1`: `U² + V² ≤ 19 (w1 * V)`. -/
theorem box_ratio_t94 {U V w1 : ℕ} (ha1 : 4 * U ≤ 9 * V) (ha2 : 4 * V ≤ 9 * U)
    (hV3 : V ≤ 3 * w1) : U ^ 2 + V ^ 2 ≤ 19 * (w1 * V) := by
  have h97 := euclid_sq_le_97_36 ha1 ha2
  have h4U : 4 * U ≤ 27 * w1 := by omega
  have hUV : 4 * (U * V) ≤ 27 * (w1 * V) := by
    rw [← Nat.mul_assoc, ← Nat.mul_assoc]; exact Nat.mul_le_mul_right V h4U
  omega

def WCandOK (U V : ℕ) : WStep → Prop
  | .sepx _ => True
  | .sepy _ => True
  | .peelx c => U ≤ 3 * c ∧ 3 * c ≤ 2 * U
  | .peely r => V ≤ 3 * r ∧ 3 * r ≤ 2 * V

theorem mem_cutsM_bounds {L c : ℕ} (h : c ∈ cutsM L) : L ≤ 3 * c ∧ 3 * c ≤ 2 * L := by
  unfold cutsM at h; simp only [List.mem_filter, decide_eq_true_eq] at h; omega

theorem mem_wCands_ok {U V : ℕ} {w : WStep} (h : w ∈ wCands U V) : WCandOK U V w := by
  unfold wCands at h
  simp only [List.mem_append, List.mem_map] at h
  rcases h with ((⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨c, hc, rfl⟩) | ⟨r, hr, rfl⟩
  · trivial
  · trivial
  · exact mem_cutsM_bounds hc
  · exact mem_cutsM_bounds hr

section
variable {goW : Bool → ℕ → ℕ → Cell → Cell → Cell → Cell → Option ZRes}

theorem wRun_dil (hg : GoodW goW) (hgd : GoodWD goW) {lp : Bool} {U V : ℕ} {s t pa pb : Cell}
    {w : WStep} {z : ZRes} (hv : wValid lp U V s t w) (hcand : WCandOK U V w)
    (hgu : wGuard lp U V s t pa pb) (h : wRun goW lp U V s t pa pb w = some z) :
    DW1 z.1 ∧ DW2 z.2.1 := by
  have hcov := wRun_sound hg hv hgu h
  obtain ⟨-, -, ch1, ch2, mz1, mz2⟩ := wcover_facts hcov
  cases w with
  | sepx c =>
    simp only [wRun] at h
    split_ifs at h with hsc
    · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨P1, h1, P2, h2, rfl⟩ := h
      exact ⟨oneJob_dil_true h1, oneJob_dil_false h2⟩
    · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨P1, h1, P2, h2, rfl⟩ := h
      exact ⟨oneJob_dil_true h1, oneJob_dil_false h2⟩
  | sepy r =>
    simp only [wRun] at h
    split_ifs at h with hsr
    · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨P1, h1, P2, h2, rfl⟩ := h
      exact ⟨oneJob_dil_true h1, oneJob_dil_false h2⟩
    · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨P1, h1, P2, h2, rfl⟩ := h
      exact ⟨oneJob_dil_true h1, oneJob_dil_false h2⟩
  | peelx c =>
    simp only [wValid, ShapeOK] at hv
    obtain ⟨-, ⟨_, _, h1, h2⟩, ⟨_, _, h3, h4⟩, -⟩ := hv
    simp only [WCandOK] at hcand
    simp only [wRun] at h
    split_ifs at h with hsc
    · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, wBack] at h
      obtain ⟨PR, hPR, ⟨z1, z2, f⟩, hz0, rfl⟩ := h
      have kR := cGo_corner hPR
      have lR := (cGo_dil hPR).2.2.1
      have cz := hg _ _ _ _ _ _ _ _ hz0
      obtain ⟨n1, n2, -⟩ := wcover_facts cz
      obtain ⟨d1', d2'⟩ := hgd _ _ _ _ _ _ _ _ hz0
      simp only at lR
      have t1 := d1'.map (fun p _ q _ => d2sq_tr (c, 0) p q)
      have t2 := d2'.map (fun p _ q _ => d2sq_tr (c, 0) p q)
      have hrat : U ^ 2 + V ^ 2 ≤ 28 * PR.length := by
        rw [lR]
        exact (box_ratio_wpeel hcand.1 (by omega) h1 h2 h3).trans (Nat.mul_le_mul_right _ (by norm_num))
      cases f
      · simp only [Bool.false_eq_true, ↓reduceIte] at ch1 ch2 mz1 mz2 ⊢
        exact ⟨t1, dw2_cx_box kR t2 ch2 (by simpa using n2) fun p hp q hq =>
          (d2sq_box_wh (mz2 p hp) (mz2 q hq)).trans hrat⟩
      · simp only [↓reduceIte] at ch1 ch2 mz1 mz2 ⊢
        refine ⟨dw1_xc_box t1 kR.reverse ch1 (by simpa using n1) fun p hp q hq => ?_, t2⟩
        rw [List.length_reverse]; exact (d2sq_box_wh (mz1 p hp) (mz1 q hq)).trans hrat
    · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨PR, hPR, ⟨z1, z2, f⟩, hz0, rfl⟩ := h
      have kR := cGo_corner hPR
      have lR := (cGo_dil hPR).2.2.1
      have cz := hg _ _ _ _ _ _ _ _ hz0
      obtain ⟨n1, n2, -⟩ := wcover_facts cz
      obtain ⟨d1', d2'⟩ := hgd _ _ _ _ _ _ _ _ hz0
      simp only at lR
      have hrat : U ^ 2 + V ^ 2 ≤ 28 * PR.length := by
        rw [lR]
        have := box_ratio_wpeel (U := U) (V := V) (c := U - c) (by omega) (by omega) h3 h4 (by omega)
        exact this.trans (Nat.mul_le_mul_right _ (by norm_num))
      cases f
      · simp only [Bool.false_eq_true, ↓reduceIte] at ch1 ch2 mz1 mz2 ⊢
        refine ⟨dw1_xc_box d1' kR.reverse ch1 n1 fun p hp q hq => ?_, d2'⟩
        rw [List.length_reverse]; exact (d2sq_box_wh (mz1 p hp) (mz1 q hq)).trans hrat
      · simp only [↓reduceIte] at ch1 ch2 mz1 mz2 ⊢
        exact ⟨d1', dw2_cx_box kR d2' ch2 n2 fun p hp q hq =>
          (d2sq_box_wh (mz2 p hp) (mz2 q hq)).trans hrat⟩
  | peely r =>
    simp only [wValid, ShapeOK] at hv
    obtain ⟨-, ⟨_, _, h1, h2⟩, ⟨_, _, h3, h4⟩, -⟩ := hv
    simp only [WCandOK] at hcand
    simp only [wRun] at h
    split_ifs at h with hsr
    · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, wBack] at h
      obtain ⟨PR, hPR, ⟨z1, z2, f⟩, hz0, rfl⟩ := h
      have kR := cGo_corner hPR
      have lR := (cGo_dil hPR).2.2.1
      have cz := hg _ _ _ _ _ _ _ _ hz0
      obtain ⟨n1, n2, -, -, m1, m2⟩ := wcover_facts cz
      obtain ⟨d1', d2'⟩ := hgd _ _ _ _ _ _ _ _ hz0
      simp only at lR
      have t1 := d1'.map (fun p hp q hq => d2sq_fto (k := (lp, lp)) (m1 p hp) (m1 q hq))
      have t2 := d2'.map (fun p hp q hq => d2sq_fto (k := (lp, lp)) (m2 p hp) (m2 q hq))
      have hrat : U ^ 2 + V ^ 2 ≤ 28 * PR.length := by
        rw [lR]
        have := box_ratio_wpeel (U := V) (V := U) (c := r) hcand.1 (by omega) h2 h1 h4
        rw [Nat.add_comm, Nat.mul_comm r U] at this
        exact this.trans (Nat.mul_le_mul_right _ (by norm_num))
      cases f
      · simp only [Bool.false_eq_true, ↓reduceIte] at ch1 ch2 mz1 mz2 ⊢
        exact ⟨t1, dw2_cx_box kR t2 ch2 (by simpa using n2) fun p hp q hq =>
          (d2sq_box_wh (mz2 p hp) (mz2 q hq)).trans hrat⟩
      · simp only [↓reduceIte] at ch1 ch2 mz1 mz2 ⊢
        refine ⟨dw1_xc_box t1 kR.reverse ch1 (by simpa using n1) fun p hp q hq => ?_, t2⟩
        rw [List.length_reverse]; exact (d2sq_box_wh (mz1 p hp) (mz1 q hq)).trans hrat
    · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨PR, hPR, ⟨z1, z2, f⟩, hz0, rfl⟩ := h
      have kR := cGo_corner hPR
      have lR := (cGo_dil hPR).2.2.1
      have cz := hg _ _ _ _ _ _ _ _ hz0
      obtain ⟨n1, n2, -⟩ := wcover_facts cz
      obtain ⟨d1', d2'⟩ := hgd _ _ _ _ _ _ _ _ hz0
      simp only at lR
      have hrat : U ^ 2 + V ^ 2 ≤ 28 * PR.length := by
        rw [lR]
        have := box_ratio_wpeel (U := V) (V := U) (c := V - r) (by omega) (by omega) h4 h3 (by omega)
        rw [Nat.add_comm, Nat.mul_comm (V - r) U] at this
        exact this.trans (Nat.mul_le_mul_right _ (by norm_num))
      cases f
      · simp only [Bool.false_eq_true, ↓reduceIte] at ch1 ch2 mz1 mz2 ⊢
        exact ⟨d1', dw2_cx_box kR d2' ch2 n2 fun p hp q hq =>
          (d2sq_box_wh (mz2 p hp) (mz2 q hq)).trans hrat⟩
      · simp only [↓reduceIte] at ch1 ch2 mz1 mz2 ⊢
        refine ⟨dw1_xc_box d1' kR.reverse ch1 n1 fun p hp q hq => ?_, d2'⟩
        rw [List.length_reverse]; exact (d2sq_box_wh (mz1 p hp) (mz1 q hq)).trans hrat

theorem wCan_dil (hg : GoodW goW) (hgd : GoodWD goW) {lp : Bool} {U V : ℕ} {s t pa pb : Cell}
    {z : ZRes} (h : wCan goW lp U V s t pa pb = some z) : DW1 z.1 ∧ DW2 z.2.1 := by
  unfold wCan at h
  by_cases hgu : wGuard lp U V s t pa pb
  · simp only [hgu, not_true_eq_false, ↓reduceIte] at h
    split at h
    · rename_i z0 heq
      split_ifs at heq with hsm
      cases h
      exact wTabT_dil hsm heq
    · split_ifs at h
      split at h
      · rename_i w hw
        unfold wPlan at hw
        have hv := List.find?_some hw
        have hmem := mem_wCands_ok (mem_wCandsOrd.1 (List.mem_of_find?_eq_some hw))
        simp only [decide_eq_true_eq] at hv
        exact wRun_dil hg hgd hv hmem hgu h
      · exact absurd h (by simp)
  · simp [hgu] at h

end

theorem wGo_dil : ∀ n, GoodWD (wGo n)
  | 0 => fun _ _ _ _ _ _ _ _ h => by simp [wGo] at h
  | n + 1 => fun _ _ _ _ _ _ _ _ h => wCan_dil (wGo_sound n) (wGo_dil n) h

/-! ## T steps -/

theorem chain_left {P Q : List Cell} (h : (P ++ Q).IsChain Adj) : P.IsChain Adj :=
  (List.isChain_append.1 h).1

theorem chain_right {P Q : List Cell} (h : (P ++ Q).IsChain Adj) : Q.IsChain Adj :=
  (List.isChain_append.1 h).2.1

theorem getLast?_append_right {P Q : List Cell} (hQ : Q ≠ []) : (P ++ Q).getLast? = Q.getLast? :=
  List.getLast?_append_of_ne_nil _ hQ

theorem tSep_dil {U V : ℕ} {s t : Cell} {c j : ℕ} {P : List Cell}
    (h : tSep U V s t c j = some P) : SegB 56 P := by
  have ch := (cover1_facts (tSep_sound h)).2.1
  unfold tSep at h
  split_ifs at h with h1 h2
  · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨P1, hP1, P2, hP2, rfl⟩ := h
    obtain ⟨u, v, hu, hv, huv⟩ := junction ch (oneJob_ne_true hP1) (oneJob_ne_false hP2)
    have d1' := oneJob_dil_true27 hP1
    have d2' := oneJob_dil_false27 hP2
    exact seg_join (d1'.2.mono (by norm_num)) (d2'.2.mono (by norm_num)) d1'.1 d2'.1 ch hu hv huv (by omega)
  · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨P1, hP1, P2, hP2, rfl⟩ := h
    obtain ⟨u, v, hu, hv, huv⟩ := junction ch (oneJob_ne_true hP1) (oneJob_ne_false hP2)
    have d1' := oneJob_dil_true27 hP1
    have d2' := oneJob_dil_false27 hP2
    exact seg_join (d1'.2.mono (by norm_num)) (d2'.2.mono (by norm_num)) d1'.1 d2'.1 ch hu hv huv (by omega)

theorem seg3_of_chain_box {A F B : List Cell} (hA : DW1 A) (hF : Corner F) (hB : DW2 B)
    (ch : (A ++ F ++ B).IsChain Adj) (nA : A ≠ []) (nB : B ≠ [])
    (hbox : ∀ x ∈ A ++ F ++ B, ∀ y ∈ A ++ F ++ B, d2sq x y ≤ 56 * F.length) :
    SegB 56 (A ++ F ++ B) := by
  obtain ⟨u1, v1, hu1, hv1, a1⟩ := junction (chain_left ch) nA hF.ne
  obtain ⟨u2, v2, hu2', hv2, a2⟩ := junction ch (append_ne_nil nA) nB
  rw [getLast?_append_right hF.ne] at hu2'
  exact seg_join3_box (hA.2.mono (by norm_num)) (hF.seg.mono (by norm_num)) (hB.2.mono (by norm_num))
    hA.1 hF.pre hF.suf hB.1 ch hu1 hv1 a1 hu2' hv2 a2 (by omega) (by omega) hbox

theorem seg4_of_chain_big1 {A F1 F2 B : List Cell} (hA : DW1 A) (h1 : Corner F1) (h2 : Corner F2)
    (hB : DW2 B) (ch : (A ++ F1 ++ F2 ++ B).IsChain Adj) (nA : A ≠ []) (nB : B ≠ [])
    (hbox : ∀ x ∈ A ++ F1 ++ F2 ++ B, ∀ y ∈ A ++ F1 ++ F2 ++ B, d2sq x y ≤ 56 * F1.length) :
    SegB 56 (A ++ F1 ++ F2 ++ B) := by
  have chL := chain_left ch
  obtain ⟨u1, v1, hu1, hv1, a1⟩ := junction (chain_left chL) nA h1.ne
  obtain ⟨u2, v2, hu2, hv2, a2⟩ := junction chL (append_ne_nil nA) h2.ne
  rw [getLast?_append_right h1.ne] at hu2
  obtain ⟨u3, v3, hu3, hv3, a3⟩ := junction ch (append_ne_nil (append_ne_nil nA)) nB
  rw [getLast?_append_right h2.ne] at hu3
  exact seg_join4_big1 (hA.2.mono (by norm_num)) (h1.seg.mono (by norm_num)) (h2.seg.mono (by norm_num))
    (hB.2.mono (by norm_num)) hA.1 h1.pre h1.suf h2.pre h2.suf hB.1 h2.fat ch
    hu1 hv1 a1 hu2 hv2 a2 hu3 hv3 a3 (by omega) (by omega) (by omega) hbox

theorem seg4_of_chain_big2 {A F1 F2 B : List Cell} (hA : DW1 A) (h1 : Corner F1) (h2 : Corner F2)
    (hB : DW2 B) (ch : (A ++ F1 ++ F2 ++ B).IsChain Adj) (nA : A ≠ []) (nB : B ≠ [])
    (hbox : ∀ x ∈ A ++ F1 ++ F2 ++ B, ∀ y ∈ A ++ F1 ++ F2 ++ B, d2sq x y ≤ 56 * F2.length) :
    SegB 56 (A ++ F1 ++ F2 ++ B) := by
  have chL := chain_left ch
  obtain ⟨u1, v1, hu1, hv1, a1⟩ := junction (chain_left chL) nA h1.ne
  obtain ⟨u2, v2, hu2, hv2, a2⟩ := junction chL (append_ne_nil nA) h2.ne
  rw [getLast?_append_right h1.ne] at hu2
  obtain ⟨u3, v3, hu3, hv3, a3⟩ := junction ch (append_ne_nil (append_ne_nil nA)) nB
  rw [getLast?_append_right h2.ne] at hu3
  exact seg_join4_big2 (hA.2.mono (by norm_num)) (h1.seg.mono (by norm_num)) (h2.seg.mono (by norm_num))
    (hB.2.mono (by norm_num)) hA.1 h1.pre h1.suf h2.pre h2.suf hB.1 h1.fat ch
    hu1 hv1 a1 hu2 hv2 a2 hu3 hv3 a3 (by omega) (by omega) (by omega) hbox

theorem tZoom_dil {n U V : ℕ} {s t : Cell} {c r : ℕ} {sp a : Bool} {P : List Cell}
    (ha1 : 4 * U ≤ 9 * V) (ha2 : 4 * V ≤ 9 * U)
    (h : tZoom n U V s t c r sp a = some P) : SegB 56 P := by
  obtain ⟨-, ch, hmem⟩ := cover1_facts (tZoom_sound (wGo_sound n) h)
  by_cases hin : s.1 < c ∧ s.2 < r ∧ t.1 < c ∧ t.2 < r
  swap
  · simp [tZoom, hin] at h
  cases sp
  · simp only [tZoom, hin, and_self, not_true_eq_false, ↓reduceIte, Option.bind_eq_some_iff,
      Option.map_eq_some_iff] at h
    obtain ⟨P1, hP1, P2, hP2, ⟨z1, z2, f⟩, hz, rfl⟩ := h
    have kA := cGo_corner hP1
    have kB := cGo_corner hP2
    obtain ⟨-, -, l1, s1⟩ := cGo_dil hP1
    unfold ShapeOK at s1; simp only at l1 s1
    have hrat : U ^ 2 + V ^ 2 ≤ 56 * P1.length := by
      rw [l1]; exact (box_ratio_t94 ha1 ha2 s1.2.2.2).trans (Nat.mul_le_mul_right _ (by norm_num))
    obtain ⟨d1', d2'⟩ := wGo_dil n _ _ _ _ _ _ _ _ hz
    obtain ⟨n1, n2, -⟩ := wcover_facts (wGo_sound n _ _ _ _ _ _ _ _ hz)
    cases f
    · simp only [Bool.false_eq_true, ↓reduceIte] at ch hmem ⊢
      exact seg4_of_chain_big1 d1' kA kB d2' ch n1 n2 fun p hp q hq =>
        (d2sq_box_wh (hmem p hp) (hmem q hq)).trans hrat
    · simp only [↓reduceIte] at ch hmem ⊢
      exact seg4_of_chain_big2 d1' kB.reverse kA.reverse d2' ch n1 n2 fun p hp q hq => by
        rw [List.length_reverse]; exact (d2sq_box_wh (hmem p hp) (hmem q hq)).trans hrat
  · simp only [tZoom, hin, and_self, not_true_eq_false, ↓reduceIte, Bool.true_eq_false,
      Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨P1, hP1, P2, hP2, ⟨z1, z2, f⟩, hz, rfl⟩ := h
    have kA := cGo_corner hP1
    have kB := cGo_corner hP2
    obtain ⟨-, -, l1, s1⟩ := cGo_dil hP1
    unfold ShapeOK at s1; simp only at l1 s1
    have hrat : U ^ 2 + V ^ 2 ≤ 56 * P1.length := by
      rw [l1]
      have := box_ratio_t94 (U := V) (V := U) (w1 := V - r) ha2 ha1 s1.2.2.1
      rw [Nat.add_comm, Nat.mul_comm (V - r) U] at this
      exact this.trans (Nat.mul_le_mul_right _ (by norm_num))
    obtain ⟨d1', d2'⟩ := wGo_dil n _ _ _ _ _ _ _ _ hz
    obtain ⟨n1, n2, -⟩ := wcover_facts (wGo_sound n _ _ _ _ _ _ _ _ hz)
    cases f
    · simp only [Bool.false_eq_true, ↓reduceIte] at ch hmem ⊢
      exact seg4_of_chain_big2 d1' kB.reverse kA.reverse d2' ch n1 n2 fun p hp q hq => by
        rw [List.length_reverse]; exact (d2sq_box_wh (hmem p hp) (hmem q hq)).trans hrat
    · simp only [↓reduceIte] at ch hmem ⊢
      exact seg4_of_chain_big1 d1' kA kB d2' ch n1 n2 fun p hp q hq =>
        (d2sq_box_wh (hmem p hp) (hmem q hq)).trans hrat

theorem tUturn_dil {U V : ℕ} {s t : Cell} {c r : ℕ} {a : Bool} {P : List Cell}
    (ha1 : 4 * U ≤ 9 * V) (ha2 : 4 * V ≤ 9 * U)
    (h : tUturn U V s t c r a = some P) : SegB 56 P := by
  obtain ⟨-, ch, hmem⟩ := cover1_facts (tUturn_sound h)
  by_cases hin : c ≤ s.1 ∧ c ≤ t.1
  swap
  · simp [tUturn, hin] at h
  simp only [tUturn, hin, and_self, not_true_eq_false, ↓reduceIte, Option.bind_eq_some_iff] at h
  obtain ⟨PC, hPC, h⟩ := h
  have kC := cGo_corner hPC
  obtain ⟨-, -, lC, sC⟩ := cGo_dil hPC
  unfold ShapeOK at sC; simp only at lC sC
  have hrat : U ^ 2 + V ^ 2 ≤ 56 * PC.length := by
    rw [lC]; exact (box_ratio_t94 ha1 ha2 sC.2.2.2).trans (Nat.mul_le_mul_right _ (by norm_num))
  by_cases h1 : s.2 < r ∧ r ≤ t.2
  · simp only [h1, and_self, ↓reduceIte, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨P0, hP0, P1, hP1, rfl⟩ := h
    exact seg3_of_chain_box (oneJob_dil_true hP0) kC (oneJob_dil_false hP1) ch (oneJob_ne_true hP0)
      (oneJob_ne_false hP1) fun p hp q hq => (d2sq_box_wh (hmem p hp) (hmem q hq)).trans hrat
  by_cases h2 : t.2 < r ∧ r ≤ s.2
  · have h1' : ¬ (s.2 < r ∧ r ≤ t.2) := h1
    simp only [h1', h2, and_self, ↓reduceIte, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨P1, hP1, P0, hP0, rfl⟩ := h
    exact seg3_of_chain_box (oneJob_dil_true hP1) kC.reverse (oneJob_dil_false hP0) ch
      (oneJob_ne_true hP1) (oneJob_ne_false hP0) fun p hp q hq => by
        rw [List.length_reverse]; exact (d2sq_box_wh (hmem p hp) (hmem q hq)).trans hrat
  · simp [h1, h2] at h

theorem tRun_dil {n U V : ℕ} {s t : Cell} {st : TStep} {P : List Cell}
    (ha1 : 4 * U ≤ 9 * V) (ha2 : 4 * V ≤ 9 * U)
    (h : tRun n U V s t st = some P) : SegB 56 P := by
  unfold tRun at h
  obtain ⟨Q, hQ, rfl⟩ := Option.map_eq_some_iff.1 h
  have hasp : 4 * fU (boxO U V) st.frame.2 ≤ 9 * fV (boxO U V) st.frame.2 ∧
      4 * fV (boxO U V) st.frame.2 ≤ 9 * fU (boxO U V) st.frame.2 := by
    cases st.frame.2 <;> simp [fU, fV, boxO] <;> first | exact ⟨ha1, ha2⟩ | exact ⟨ha2, ha1⟩
  have hr : SegB 56 Q ∧ ∀ p ∈ Q, (boxO (fU (boxO U V) st.frame.2) (fV (boxO U V) st.frame.2)).mem p := by
    cases st with
    | sep sw c j => exact ⟨tSep_dil hQ, (cover1_facts (tSep_sound hQ)).2.2⟩
    | zoom k c r sp a =>
      exact ⟨tZoom_dil hasp.1 hasp.2 hQ, (cover1_facts (tZoom_sound (wGo_sound n) hQ)).2.2⟩
    | uturn k sw c r a =>
      exact ⟨tUturn_dil hasp.1 hasp.2 hQ, (cover1_facts (tUturn_sound hQ)).2.2⟩
  exact hr.1.map fun x hx y hy => d2sq_fto (hr.2 x hx) (hr.2 y hy)

/-- **Dilation of the T job** (Euclidean, aspect at most 9/4): every segment `S`
of a path `tCan` returns has `d2sq(ends) ≤ 56 |S|`. -/
theorem tCan_dil {U V : ℕ} {s t : Cell} {P : List Cell}
    (ha1 : 4 * U ≤ 9 * V) (ha2 : 4 * V ≤ 9 * U)
    (h : tCan U V s t = some P) : SegB 56 P := by
  unfold tCan at h
  split_ifs at h with hm
  obtain ⟨st, -, hst⟩ := List.exists_of_findSome?_eq_some h
  exact tRun_dil ha1 ha2 hst

end StGilbert.Two
