/-
SPDX-License-Identifier: CC0-1.0
Dedicated to the public domain under CC0 1.0 Universal.
-/
import StGilbert.Dil

/-!
# Dilation bounds with general constants (Euclidean)

`PreB C P`, `SufB C P`, `SegB D P`: every prefix, suffix, segment `S` of `P`
satisfies `SegLE` with constant `C` (resp. `D`): the squared Euclidean distance
`d2sq` of its ends is at most the constant times its number of cells.

* `cs2m_vec`: weighted 2D vector Cauchy–Schwarz.
* `d2sq_join2`: two adjacent moves on top of a bounded vector sum add at most
  `+ 4` to the constant (just as `d2sq_join1` adds `+ 2` for one move).
* `seg_join`: a segment across the junction of `P ++ Q` costs `C1 + C2 + 2`.
* `pre_after_end`: prefixes of `A ++ F` from an end bound `κ` of `A` and a
  prefix bound `CF` of `F` cost `κ + CF + 2`.
* `pre_box_long`, `suf_box_long`: prefixes/suffixes containing a large piece
  closed directly by the Euclidean box diameter.
* `seg_join3_box`, `seg_join3_fat`, `seg_join4_big1`, `seg_join4_big2`:
  3-piece and 4-piece segment bounds.
* `num_box_szoom`, `pre_szoom_true`: tight prefix bound `27` for `sZoom`
  when the shorter corner piece comes first.
-/

namespace StGilbert

def PreB (C : ℕ) (P : List Cell) : Prop := ∀ S, S <+: P → SegLE C S
def SufB (C : ℕ) (P : List Cell) : Prop := ∀ S, S <:+ P → SegLE C S
def SegB (D : ℕ) (P : List Cell) : Prop := ∀ S, S <:+: P → SegLE D S

theorem SegLE.mono {C C' : ℕ} {S : List Cell} (h : SegLE C S) (hC : C ≤ C') : SegLE C' S :=
  fun x y hx hy => (h x y hx hy).trans (Nat.mul_le_mul_right _ hC)

theorem PreB.mono {C C' : ℕ} {P : List Cell} (h : PreB C P) (hC : C ≤ C') : PreB C' P :=
  fun S hS => (h S hS).mono hC
theorem SufB.mono {C C' : ℕ} {P : List Cell} (h : SufB C P) (hC : C ≤ C') : SufB C' P :=
  fun S hS => (h S hS).mono hC
theorem SegB.mono {C C' : ℕ} {P : List Cell} (h : SegB C P) (hC : C ≤ C') : SegB C' P :=
  fun S hS => (h S hS).mono hC

theorem SegB.pre {D : ℕ} {P : List Cell} (h : SegB D P) : PreB D P := fun S hS => h S hS.isInfix
theorem SegB.suf {D : ℕ} {P : List Cell} (h : SegB D P) : SufB D P := fun S hS => h S hS.isInfix

theorem DilInv.preB {P : List Cell} (h : DilInv P) : PreB 15 P := h.1
theorem DilInv.sufB {P : List Cell} (h : DilInv P) : SufB 15 P := h.2.1
theorem DilInv.segB {P : List Cell} (h : DilInv P) : SegB 32 P := h.2.2

/-! ## Reversal, maps, and box bounds -/

theorem PreB.reverse {C : ℕ} {P : List Cell} (h : PreB C P) : SufB C P.reverse := by
  intro S hS
  have h' : S.reverse <+: P := by
    rw [← List.reverse_reverse S] at hS; exact List.reverse_suffix.1 hS
  simpa using (h _ h').reverse

theorem SufB.reverse {C : ℕ} {P : List Cell} (h : SufB C P) : PreB C P.reverse := by
  intro S hS
  have h' : S.reverse <:+ P := by
    rw [← List.reverse_reverse S] at hS; exact List.reverse_prefix.1 hS
  simpa using (h _ h').reverse

theorem SegB.reverse {C : ℕ} {P : List Cell} (h : SegB C P) : SegB C P.reverse := by
  intro S hS
  have h' : S.reverse <:+: P := by
    rw [← List.reverse_reverse S] at hS; exact List.reverse_infix.1 hS
  simpa using (h _ h').reverse

theorem PreB.map {C : ℕ} {f : Cell → Cell} {P : List Cell} (h : PreB C P)
    (hf : ∀ x ∈ P, ∀ y ∈ P, d2sq (f x) (f y) = d2sq x y) : PreB C (P.map f) := by
  intro S hS
  obtain ⟨m, hm, rfl⟩ := prefix_map_inv hS
  exact (h m hm).map (fun x hx y hy => hf x (hm.subset hx) y (hm.subset hy))

theorem SufB.map {C : ℕ} {f : Cell → Cell} {P : List Cell} (h : SufB C P)
    (hf : ∀ x ∈ P, ∀ y ∈ P, d2sq (f x) (f y) = d2sq x y) : SufB C (P.map f) := by
  intro S hS
  obtain ⟨m, hm, rfl⟩ := suffix_map_inv hS
  exact (h m hm).map (fun x hx y hy => hf x (hm.subset hx) y (hm.subset hy))

theorem SegB.map {C : ℕ} {f : Cell → Cell} {P : List Cell} (h : SegB C P)
    (hf : ∀ x ∈ P, ∀ y ∈ P, d2sq (f x) (f y) = d2sq x y) : SegB C (P.map f) := by
  intro S hS
  obtain ⟨m, hm, rfl⟩ := infix_map_inv hS
  exact (h m hm).map (fun x hx y hy => hf x (hm.subset hx) y (hm.subset hy))

theorem Diam2LE.endLE {p q C : ℕ} {P : List Cell} (h : Diam2LE p q P) (hq : 1 ≤ q)
    (hC : p ≤ q * C) : SegLE C P := by
  intro x y hx hy
  have h1 := h x (List.mem_of_mem_head? hx) y (List.mem_of_getLast? hy)
  have h2 : q * d2sq x y ≤ q * (C * P.length) := by
    calc q * d2sq x y ≤ p * P.length := h1
      _ ≤ (q * C) * P.length := Nat.mul_le_mul_right _ hC
      _ = q * (C * P.length) := by ring
  exact Nat.le_of_mul_le_mul_left h2 hq

theorem Diam2LE.reverse {p q : ℕ} {P : List Cell} (h : Diam2LE p q P) : Diam2LE p q P.reverse := by
  intro x hx y hy
  rw [List.length_reverse]
  exact h x (List.mem_reverse.1 hx) y (List.mem_reverse.1 hy)

theorem Diam2LE.map {p q : ℕ} {f : Cell → Cell} {P : List Cell} (h : Diam2LE p q P)
    (hf : ∀ x ∈ P, ∀ y ∈ P, d2sq (f x) (f y) = d2sq x y) : Diam2LE p q (P.map f) := by
  intro x hx y hy
  rw [List.mem_map] at hx hy
  obtain ⟨x', hx', rfl⟩ := hx
  obtain ⟨y', hy', rfl⟩ := hy
  rw [hf x' hx' y' hy', List.length_map]
  exact h x' hx' y' hy'

/-- Every segment of a chain inside a box of squared Euclidean diameter at most
`K²` has `d2sq x y ≤ K · |S|`. -/
theorem segB_box_euclid {P : List Cell} {B : Box} {K : ℕ} (hc : P.IsChain Adj)
    (hB : ∀ p ∈ P, B.mem p) (hK : (B.w - 1) ^ 2 + (B.h - 1) ^ 2 ≤ K ^ 2) : SegB K P :=
  fun _ hS => seg_box_euclid (hc.infix hS) (fun p hp => hB p (hS.subset hp)) hK

theorem suffix_append_cases {α : Type*} {S X Y : List α} (h : S <:+ X ++ Y) :
    S <:+ Y ∨ ∃ S0, S0 <:+ X ∧ S = S0 ++ Y := by
  rcases List.suffix_or_suffix_of_suffix h (List.suffix_append X Y) with h1 | ⟨S0, rfl⟩
  · exact Or.inl h1
  · right
    refine ⟨S0, ?_, rfl⟩
    obtain ⟨t, ht⟩ := h
    exact ⟨t, List.append_cancel_right (by rw [← ht, List.append_assoc])⟩

/-! ## Weighted 2D vector Cauchy–Schwarz and 2-junction arithmetic -/

/-- Weighted 2D vector Cauchy–Schwarz: if `m |a|² ≤ A p` and `m |b|² ≤ B q`
then `m |a + b|² ≤ (A + B) (p + q)`. -/
theorem cs2m_vec {m ax ay bx by' A B p q : ℕ}
    (ha : m * (ax ^ 2 + ay ^ 2) ≤ A * p) (hb : m * (bx ^ 2 + by' ^ 2) ≤ B * q) :
    m * ((ax + bx) ^ 2 + (ay + by') ^ 2) ≤ (A + B) * (p + q) := by
  have hcross : (m * (ax * bx + ay * by')) ^ 2 ≤ (A * q) * (B * p) := by
    have h1 : ((ax : ℤ) * bx + ay * by') ^ 2 ≤ ((ax : ℤ) ^ 2 + ay ^ 2) * ((bx : ℤ) ^ 2 + by' ^ 2) := by
      nlinarith [sq_nonneg ((ax : ℤ) * by' - ay * bx)]
    have h1' : (ax * bx + ay * by') ^ 2 ≤ (ax ^ 2 + ay ^ 2) * (bx ^ 2 + by' ^ 2) := by
      exact_mod_cast h1
    calc (m * (ax * bx + ay * by')) ^ 2 = m * m * (ax * bx + ay * by') ^ 2 := by ring
      _ ≤ m * m * ((ax ^ 2 + ay ^ 2) * (bx ^ 2 + by' ^ 2)) := Nat.mul_le_mul_left _ h1'
      _ = (m * (ax ^ 2 + ay ^ 2)) * (m * (bx ^ 2 + by' ^ 2)) := by ring
      _ ≤ (A * p) * (B * q) := Nat.mul_le_mul ha hb
      _ = (A * q) * (B * p) := by ring
  have h2 : (2 * (m * (ax * bx + ay * by'))) ^ 2 ≤ (A * q + B * p) ^ 2 := by
    have : ((2 * (m * (ax * bx + ay * by')) : ℕ) : ℤ) ^ 2 ≤ ((A * q + B * p : ℕ) : ℤ) ^ 2 := by
      push_cast
      have hc : ((m : ℤ) * ((ax : ℤ) * bx + ay * by')) ^ 2 ≤ ((A : ℤ) * q) * ((B : ℤ) * p) := by
        exact_mod_cast hcross
      nlinarith [sq_nonneg ((A : ℤ) * q - B * p)]
    exact_mod_cast this
  have h3 : 2 * (m * (ax * bx + ay * by')) ≤ A * q + B * p := (Nat.pow_le_pow_iff_left (by norm_num)).1 h2
  nlinarith

/-- Two adjacent moves on top of a bounded vector sum `(Xx, Xy)` add at most `+ 4`. -/
theorem d2sq_join2 {x y : Cell} {Xx Xy ux uy T L D : ℕ}
    (hx : dx x y ≤ Xx + ux) (hy : dy x y ≤ Xy + uy)
    (hX : Xx ^ 2 + Xy ^ 2 ≤ T * L) (hu : ux ^ 2 + uy ^ 2 ≤ 4)
    (htriv : d2sq x y ≤ (L - 1) ^ 2) (hD : T + 4 ≤ D) : d2sq x y ≤ D * L := by
  by_cases hsm : L ≤ D + 1
  · calc d2sq x y ≤ (L - 1) ^ 2 := htriv
      _ = (L - 1) * (L - 1) := by ring
      _ ≤ D * L := Nat.mul_le_mul (by omega) (by omega)
  · have htr : d2sq x y ≤ (Xx + ux) ^ 2 + (Xy + uy) ^ 2 :=
      Nat.add_le_add (Nat.pow_le_pow_left hx 2) (Nat.pow_le_pow_left hy 2)
    have hL : T + 6 ≤ L := by omega
    have hdot : (Xx * ux + Xy * uy) ^ 2 ≤ 4 * T * L := by
      have h1 : ((Xx : ℤ) * ux + Xy * uy) ^ 2 ≤ ((Xx : ℤ) ^ 2 + Xy ^ 2) * ((ux : ℤ) ^ 2 + uy ^ 2) := by
        nlinarith [sq_nonneg ((Xx : ℤ) * uy - Xy * ux)]
      have h1' : (Xx * ux + Xy * uy) ^ 2 ≤ (Xx ^ 2 + Xy ^ 2) * (ux ^ 2 + uy ^ 2) := by
        exact_mod_cast h1
      calc (Xx * ux + Xy * uy) ^ 2 ≤ (Xx ^ 2 + Xy ^ 2) * (ux ^ 2 + uy ^ 2) := h1'
        _ ≤ (T * L) * 4 := Nat.mul_le_mul hX hu
        _ = 4 * T * L := by ring
    have hsq : (2 * (Xx * ux + Xy * uy)) ^ 2 ≤ (4 * L - 4) ^ 2 := by
      have : ((2 * (Xx * ux + Xy * uy) : ℕ) : ℤ) ^ 2 ≤ ((4 * L - 4 : ℕ) : ℤ) ^ 2 := by
        have hd' : ((Xx * ux + Xy * uy : ℕ) : ℤ) ^ 2 ≤ 4 * (T : ℤ) * L := by exact_mod_cast hdot
        have hL' : (T : ℤ) + 6 ≤ L := by exact_mod_cast hL
        have h4L : ((4 * L - 4 : ℕ) : ℤ) = 4 * (L : ℤ) - 4 := by omega
        rw [h4L]
        push_cast
        nlinarith
      exact_mod_cast this
    have h2 : 2 * (Xx * ux + Xy * uy) ≤ 4 * L - 4 := (Nat.pow_le_pow_iff_left (by norm_num)).1 hsq
    have hexp : (Xx + ux) ^ 2 + (Xy + uy) ^ 2 = (Xx ^ 2 + Xy ^ 2) + 2 * (Xx * ux + Xy * uy) + (ux ^ 2 + uy ^ 2) := by
      ring
    have hTD : (T + 4) * L ≤ D * L := Nat.mul_le_mul_right _ hD
    have hadd : (T + 4) * L = T * L + 4 * L := by ring
    omega

theorem adj2_norm {u1 v1 u2 v2 : Cell} (h1 : Adj u1 v1) (h2 : Adj u2 v2) :
    (dx u1 v1 + dx u2 v2) ^ 2 + (dy u1 v1 + dy u2 v2) ^ 2 ≤ 4 := by
  have d11 := d1_adj h1
  have d12 := d1_adj h2
  unfold d1 at d11 d12
  rcases (by omega : dx u1 v1 = 1 ∧ dy u1 v1 = 0 ∨ dx u1 v1 = 0 ∧ dy u1 v1 = 1) with ⟨a, b⟩ | ⟨a, b⟩ <;>
    rcases (by omega : dx u2 v2 = 1 ∧ dy u2 v2 = 0 ∨ dx u2 v2 = 0 ∧ dy u2 v2 = 1) with ⟨c, d⟩ | ⟨c, d⟩ <;>
    simp [a, b, c, d]

/-! ## Joins -/

/-- **Segments across one junction**: costs `C1 + C2 + 2`. -/
theorem seg_join {P Q : List Cell} {u v : Cell} {C1 C2 D : ℕ} (gP : SegB D P) (gQ : SegB D Q)
    (sP : SufB C1 P) (pQ : PreB C2 Q) (hch : (P ++ Q).IsChain Adj) (hu : P.getLast? = some u)
    (hv : Q.head? = some v) (huv : Adj u v) (hD : C1 + C2 + 2 ≤ D) : SegB D (P ++ Q) := by
  intro S hS x y hx hy
  rcases infix_append_cases hS with h | h | ⟨S1, S2, rfl, h1, h2⟩
  · exact gP S h x y hx hy
  · exact gQ S h x y hx hy
  · by_cases e1 : S1 = []
    · subst e1
      rw [List.nil_append] at hx hy ⊢
      exact gQ S2 h2.isInfix x y hx hy
    by_cases e2 : S2 = []
    · subst e2
      rw [List.append_nil] at hx hy ⊢
      exact gP S1 h1.isInfix x y hx hy
    have hx1 : S1.head? = some x := by rw [← hx, List.head?_append_of_ne_nil _ e1]
    have hy2 : S2.getLast? = some y := by rw [← hy, List.getLast?_append_of_ne_nil _ e2]
    have hu1 : S1.getLast? = some u := by rw [suffix_getLast? h1 e1, hu]
    have hv2 : S2.head? = some v := by rw [prefix_head? h2 e2, hv]
    have ha := sP S1 h1 x u hx1 hu1
    have hb := pQ S2 h2 v y hv2 hy2
    have htriv := chain_d2sq (hch.infix hS) hx hy
    rw [List.length_append] at htriv ⊢
    exact d2sq_join1 ha hb huv htriv hD

/-- **Prefixes reaching into a second piece**: `A ++ F` where `A` has end bound
`κ` and `F` has prefix bound `CF`; costs `κ + CF + 2`. -/
theorem pre_after_end {A F : List Cell} {u v : Cell} {κ CF C : ℕ} (pA : PreB C A)
    (hA : SegLE κ A) (pF : PreB CF F) (hch : (A ++ F).IsChain Adj)
    (hu : A.getLast? = some u) (hv : F.head? = some v) (huv : Adj u v)
    (hC : κ + CF + 2 ≤ C) : PreB C (A ++ F) := by
  have hAne : A ≠ [] := by rintro rfl; simp at hu
  intro S hS x y hx hy
  rcases List.prefix_or_prefix_of_prefix hS (List.prefix_append A F) with h | h
  · exact pA S h x y hx hy
  · obtain ⟨S2, rfl⟩ := h
    have hS2 : S2 <+: F := (List.prefix_append_right_inj A).1 hS
    by_cases e2 : S2 = []
    · subst e2
      rw [List.append_nil] at hx hy ⊢
      exact pA A (List.prefix_refl A) x y hx hy
    · have hxA : A.head? = some x := by rw [← hx, List.head?_append_of_ne_nil _ hAne]
      have hy2 : S2.getLast? = some y := by rw [← hy, List.getLast?_append_of_ne_nil _ e2]
      have hv2 : S2.head? = some v := by rw [prefix_head? hS2 e2, hv]
      have ha := hA x u hxA hu
      have hb := pF S2 hS2 v y hv2 hy2
      have htriv := chain_d2sq (hch.infix hS.isInfix) hx hy
      rw [List.length_append] at htriv ⊢
      exact d2sq_join1 ha hb huv htriv hC

/-- **Long prefixes** closed directly by the Euclidean box diameter. -/
theorem pre_box_long {X Y : List Cell} {C : ℕ} (pX : PreB C X)
    (hbox : ∀ x ∈ X ++ Y, ∀ y ∈ X ++ Y, d2sq x y ≤ C * X.length) : PreB C (X ++ Y) := by
  intro S hS x y hx hy
  rcases List.prefix_or_prefix_of_prefix hS (List.prefix_append X Y) with h | h
  · exact pX S h x y hx hy
  · have h1 := hbox x (hS.subset (List.mem_of_mem_head? hx)) y (hS.subset (List.mem_of_getLast? hy))
    exact h1.trans (Nat.mul_le_mul_left C h.length_le)

/-- **Long suffixes** closed directly by the Euclidean box diameter. -/
theorem suf_box_long {X Y : List Cell} {C : ℕ} (sX : SufB C X)
    (hbox : ∀ x ∈ Y ++ X, ∀ y ∈ Y ++ X, d2sq x y ≤ C * X.length) : SufB C (Y ++ X) := by
  intro S hS x y hx hy
  rcases List.suffix_or_suffix_of_suffix hS (List.suffix_append Y X) with h | h
  · exact sX S h x y hx hy
  · have h1 := hbox x (hS.subset (List.mem_of_mem_head? hx)) y (hS.subset (List.mem_of_getLast? hy))
    exact h1.trans (Nat.mul_le_mul_left C h.length_le)

/-- **Segments over a large middle piece**: `A ++ F ++ B` where any segment
covering all of `F` is closed directly by the Euclidean box diameter. -/
theorem seg_join3_box {A F B : List Cell} {u1 v1 u2 v2 : Cell} {C1 CF1 CF2 C2 D : ℕ}
    (gA : SegB D A) (gF : SegB D F) (gB : SegB D B)
    (sA : SufB C1 A) (pF : PreB CF1 F) (sF : SufB CF2 F) (pB : PreB C2 B)
    (hch : (A ++ F ++ B).IsChain Adj)
    (hu1 : A.getLast? = some u1) (hv1 : F.head? = some v1) (h1 : Adj u1 v1)
    (hu2 : F.getLast? = some u2) (hv2 : B.head? = some v2) (h2 : Adj u2 v2)
    (hD1 : C1 + CF1 + 2 ≤ D) (hD2 : CF2 + C2 + 2 ≤ D)
    (hbox : ∀ x ∈ A ++ F ++ B, ∀ y ∈ A ++ F ++ B, d2sq x y ≤ D * F.length) :
    SegB D (A ++ F ++ B) := by
  have hFne : F ≠ [] := by rintro rfl; simp at hv1
  have hch_assoc : (A ++ (F ++ B)).IsChain Adj := by rwa [← List.append_assoc]
  have hch_FB : (F ++ B).IsChain Adj := (List.isChain_append.1 hch_assoc).2.1
  have gFB : SegB D (F ++ B) := seg_join gF gB sF pB hch_FB hu2 hv2 h2 hD2
  intro S hS x y hx hy
  have hS' : S <:+: A ++ (F ++ B) := by rwa [← List.append_assoc]
  rcases infix_append_cases hS' with h | h | ⟨S1, S2, rfl, hs1, hs2⟩
  · exact gA S h x y hx hy
  · exact gFB S h x y hx hy
  · by_cases e1 : S1 = []
    · subst e1; rw [List.nil_append] at hx hy ⊢; exact gFB S2 hs2.isInfix x y hx hy
    by_cases e2 : S2 = []
    · subst e2; rw [List.append_nil] at hx hy ⊢; exact gA S1 hs1.isInfix x y hx hy
    rcases List.prefix_or_prefix_of_prefix hs2 (List.prefix_append F B) with h | h
    · have hx1 : S1.head? = some x := by rw [← hx, List.head?_append_of_ne_nil _ e1]
      have hy2 : S2.getLast? = some y := by rw [← hy, List.getLast?_append_of_ne_nil _ e2]
      have hu1' : S1.getLast? = some u1 := by rw [suffix_getLast? hs1 e1, hu1]
      have hv1' : S2.head? = some v1 := by
        rw [prefix_head? hs2 e2, List.head?_append_of_ne_nil _ hFne, hv1]
      have ha := sA S1 hs1 x u1 hx1 hu1'
      have hb := pF S2 h v1 y hv1' hy2
      have htriv := chain_d2sq (hch.infix hS) hx hy
      rw [List.length_append] at htriv ⊢
      exact d2sq_join1 ha hb h1 htriv hD1
    · have hlen : F.length ≤ (S1 ++ S2).length := by
        have := h.length_le; simp only [List.length_append]; omega
      exact (hbox x (hS.subset (List.mem_of_mem_head? hx)) y
        (hS.subset (List.mem_of_getLast? hy))).trans (Nat.mul_le_mul_left D hlen)

/-- **Segments over a fat middle piece**: `A ++ F ++ B` with `Diam2LE 10 3 F`
(so `d2sq ≤ 4 |F|` on `F`); crossing `F` costs `C1 + 4 + C2 + 4`. -/
theorem seg_join3_fat {A F B : List Cell} {u1 v1 u2 v2 : Cell} {C1 CF1 CF2 C2 D : ℕ}
    (gA : SegB D A) (gF : SegB D F) (gB : SegB D B)
    (sA : SufB C1 A) (pF : PreB CF1 F) (sF : SufB CF2 F) (pB : PreB C2 B)
    (hF : Diam2LE 10 3 F) (hch : (A ++ F ++ B).IsChain Adj)
    (hu1 : A.getLast? = some u1) (hv1 : F.head? = some v1) (h1 : Adj u1 v1)
    (hu2 : F.getLast? = some u2) (hv2 : B.head? = some v2) (h2 : Adj u2 v2)
    (hD1 : C1 + CF1 + 2 ≤ D) (hD2 : CF2 + C2 + 2 ≤ D) (hD3 : C1 + 4 + C2 + 4 ≤ D) :
    SegB D (A ++ F ++ B) := by
  have hFne : F ≠ [] := by rintro rfl; simp at hv1
  have hch_assoc : (A ++ (F ++ B)).IsChain Adj := by rwa [← List.append_assoc]
  have hch_FB : (F ++ B).IsChain Adj := (List.isChain_append.1 hch_assoc).2.1
  have gFB : SegB D (F ++ B) := seg_join gF gB sF pB hch_FB hu2 hv2 h2 hD2
  intro S hS x y hx hy
  have hS' : S <:+: A ++ (F ++ B) := by rwa [← List.append_assoc]
  rcases infix_append_cases hS' with h | h | ⟨S1, S2, rfl, hs1, hs2⟩
  · exact gA S h x y hx hy
  · exact gFB S h x y hx hy
  · by_cases e1 : S1 = []
    · subst e1; rw [List.nil_append] at hx hy ⊢; exact gFB S2 hs2.isInfix x y hx hy
    by_cases e2 : S2 = []
    · subst e2; rw [List.append_nil] at hx hy ⊢; exact gA S1 hs1.isInfix x y hx hy
    have hx1 : S1.head? = some x := by rw [← hx, List.head?_append_of_ne_nil _ e1]
    have hu1' : S1.getLast? = some u1 := by rw [suffix_getLast? hs1 e1, hu1]
    have ha := sA S1 hs1 x u1 hx1 hu1'
    rcases List.prefix_or_prefix_of_prefix hs2 (List.prefix_append F B) with h | h
    · have hy2 : S2.getLast? = some y := by rw [← hy, List.getLast?_append_of_ne_nil _ e2]
      have hv1' : S2.head? = some v1 := by
        rw [prefix_head? hs2 e2, List.head?_append_of_ne_nil _ hFne, hv1]
      have hb := pF S2 h v1 y hv1' hy2
      have htriv := chain_d2sq (hch.infix hS) hx hy
      rw [List.length_append] at htriv ⊢
      exact d2sq_join1 ha hb h1 htriv hD1
    · obtain ⟨S3, rfl⟩ := h
      have hs3 : S3 <+: B := (List.prefix_append_right_inj F).1 hs2
      by_cases e3 : S3 = []
      · subst e3
        rw [List.append_nil] at hx hy hS ⊢
        have hyF : F.getLast? = some y := by rw [← hy, List.getLast?_append_of_ne_nil _ hFne]
        have hb := pF F (List.prefix_refl F) v1 y hv1 hyF
        have htriv := chain_d2sq (hch.infix hS) hx hy
        rw [List.length_append] at htriv ⊢
        exact d2sq_join1 ha hb h1 htriv hD1
      · have hy3 : S3.getLast? = some y := by
          rw [← hy, ← List.append_assoc, List.getLast?_append_of_ne_nil _ e3]
        have hv3 : S3.head? = some v2 := by rw [prefix_head? hs3 e3, hv2]
        have hb := pB S3 hs3 v2 y hv3 hy3
        have hdia : d2sq v1 u2 ≤ 4 * F.length :=
          hF.endLE (by norm_num) (by norm_num) v1 u2 hv1 hu2
        have hcs : (dx x u1 + dx v1 u2 + dx v2 y) ^ 2 + (dy x u1 + dy v1 u2 + dy v2 y) ^ 2 ≤
            (C1 + 4 + C2) * (S1.length + F.length + S3.length) :=
          cs2_vec (cs2_vec ha hdia) hb
        have hdx : dx x y ≤ (dx x u1 + dx v1 u2 + dx v2 y) + (dx u1 v1 + dx u2 v2) := by
          have := dx_tri x u1 y; have := dx_tri u1 v1 y; have := dx_tri v1 u2 y
          have := dx_tri u2 v2 y; omega
        have hdy : dy x y ≤ (dy x u1 + dy v1 u2 + dy v2 y) + (dy u1 v1 + dy u2 v2) := by
          have := dy_tri x u1 y; have := dy_tri u1 v1 y; have := dy_tri v1 u2 y
          have := dy_tri u2 v2 y; omega
        have htriv := chain_d2sq (hch.infix hS) hx hy
        have hlen : (S1 ++ (F ++ S3)).length = S1.length + F.length + S3.length := by
          simp only [List.length_append]; omega
        rw [hlen] at htriv ⊢
        exact d2sq_join2 hdx hdy hcs (adj2_norm h1 h2) htriv hD3

/-- **4-piece segments where `F1` is large** (`d2sq ≤ D |F1|`) and `F2` is fat
(`Diam2LE 10 3 F2`), for `A ++ F1 ++ F2 ++ B`. -/
theorem seg_join4_big1 {A F1 F2 B : List Cell} {u1 v1 u2 v2 u3 v3 : Cell} {C1 C2 D : ℕ}
    (gA : SegB D A) (g1 : SegB D F1) (g2 : SegB D F2) (gB : SegB D B)
    (sA : SufB C1 A) (p1 : PreB 15 F1) (s1 : SufB 15 F1) (p2 : PreB 15 F2) (s2 : SufB 15 F2)
    (pB : PreB C2 B) (hF2 : Diam2LE 10 3 F2) (hch : (A ++ F1 ++ F2 ++ B).IsChain Adj)
    (hu1 : A.getLast? = some u1) (hv1 : F1.head? = some v1) (h1 : Adj u1 v1)
    (hu2 : F1.getLast? = some u2) (hv2 : F2.head? = some v2) (h2 : Adj u2 v2)
    (hu3 : F2.getLast? = some u3) (hv3 : B.head? = some v3) (h3 : Adj u3 v3)
    (hD1 : C1 + 15 + 2 ≤ D) (hD12 : 32 ≤ D) (hD2 : 15 + 4 + C2 + 4 ≤ D)
    (hbox : ∀ x ∈ A ++ F1 ++ F2 ++ B, ∀ y ∈ A ++ F1 ++ F2 ++ B, d2sq x y ≤ D * F1.length) :
    SegB D (A ++ F1 ++ F2 ++ B) := by
  have hF1ne : F1 ≠ [] := by rintro rfl; simp at hv1
  have hch_R : (F1 ++ F2 ++ B).IsChain Adj := by
    have : (A ++ (F1 ++ F2 ++ B)).IsChain Adj := by simpa [List.append_assoc] using hch
    exact (List.isChain_append.1 this).2.1
  have gR : SegB D (F1 ++ F2 ++ B) :=
    seg_join3_fat g1 g2 gB s1 p2 s2 pB hF2 hch_R hu2 hv2 h2 hu3 hv3 h3
      hD12 (by omega) hD2
  intro S hS x y hx hy
  have hS' : S <:+: A ++ (F1 ++ F2 ++ B) := by simpa [List.append_assoc] using hS
  rcases infix_append_cases hS' with h | h | ⟨S1, S2, rfl, hs1, hs2⟩
  · exact gA S h x y hx hy
  · exact gR S h x y hx hy
  · by_cases e1 : S1 = []
    · subst e1; rw [List.nil_append] at hx hy ⊢; exact gR S2 hs2.isInfix x y hx hy
    by_cases e2 : S2 = []
    · subst e2; rw [List.append_nil] at hx hy ⊢; exact gA S1 hs1.isInfix x y hx hy
    have hs2' : S2 <+: F1 ++ (F2 ++ B) := by simpa [List.append_assoc] using hs2
    rcases List.prefix_or_prefix_of_prefix hs2' (List.prefix_append F1 (F2 ++ B)) with h | h
    · have hx1 : S1.head? = some x := by rw [← hx, List.head?_append_of_ne_nil _ e1]
      have hy2 : S2.getLast? = some y := by rw [← hy, List.getLast?_append_of_ne_nil _ e2]
      have hu1' : S1.getLast? = some u1 := by rw [suffix_getLast? hs1 e1, hu1]
      have hv1' : S2.head? = some v1 := by
        rw [prefix_head? hs2' e2, List.head?_append_of_ne_nil _ hF1ne, hv1]
      have ha := sA S1 hs1 x u1 hx1 hu1'
      have hb := p1 S2 h v1 y hv1' hy2
      have htriv := chain_d2sq (hch.infix hS) hx hy
      rw [List.length_append] at htriv ⊢
      exact d2sq_join1 ha hb h1 htriv hD1
    · have hlen : F1.length ≤ (S1 ++ S2).length := by
        have := h.length_le; simp only [List.length_append]; omega
      exact (hbox x (hS.subset (List.mem_of_mem_head? hx)) y
        (hS.subset (List.mem_of_getLast? hy))).trans (Nat.mul_le_mul_left D hlen)

/-- **4-piece segments where `F2` is large** (`d2sq ≤ D |F2|`) and `F1` is fat
(`Diam2LE 10 3 F1`), obtained by reversing `seg_join4_big1`. -/
theorem seg_join4_big2 {A F1 F2 B : List Cell} {u1 v1 u2 v2 u3 v3 : Cell} {C1 C2 D : ℕ}
    (gA : SegB D A) (g1 : SegB D F1) (g2 : SegB D F2) (gB : SegB D B)
    (sA : SufB C1 A) (p1 : PreB 15 F1) (s1 : SufB 15 F1) (p2 : PreB 15 F2) (s2 : SufB 15 F2)
    (pB : PreB C2 B) (hF1 : Diam2LE 10 3 F1) (hch : (A ++ F1 ++ F2 ++ B).IsChain Adj)
    (hu1 : A.getLast? = some u1) (hv1 : F1.head? = some v1) (h1 : Adj u1 v1)
    (hu2 : F1.getLast? = some u2) (hv2 : F2.head? = some v2) (h2 : Adj u2 v2)
    (hu3 : F2.getLast? = some u3) (hv3 : B.head? = some v3) (h3 : Adj u3 v3)
    (hD1 : C2 + 15 + 2 ≤ D) (hD12 : 32 ≤ D) (hD2 : 15 + 4 + C1 + 4 ≤ D)
    (hbox : ∀ x ∈ A ++ F1 ++ F2 ++ B, ∀ y ∈ A ++ F1 ++ F2 ++ B, d2sq x y ≤ D * F2.length) :
    SegB D (A ++ F1 ++ F2 ++ B) := by
  have heq : (A ++ F1 ++ F2 ++ B).reverse = B.reverse ++ F2.reverse ++ F1.reverse ++ A.reverse := by
    simp [List.append_assoc]
  have hch' : (B.reverse ++ F2.reverse ++ F1.reverse ++ A.reverse).IsChain Adj := by
    rw [← heq]; exact List.isChain_reverse.2 (hch.imp fun _ _ h => h.symm)
  have hrev := seg_join4_big1 gB.reverse g2.reverse g1.reverse gA.reverse
    pB.reverse s2.reverse p2.reverse s1.reverse p1.reverse sA.reverse hF1.reverse hch'
    (by rw [List.getLast?_reverse]; exact hv3) (by rw [List.head?_reverse]; exact hu3) h3.symm
    (by rw [List.getLast?_reverse]; exact hv2) (by rw [List.head?_reverse]; exact hu2) h2.symm
    (by rw [List.getLast?_reverse]; exact hv1) (by rw [List.head?_reverse]; exact hu1) h1.symm
    hD1 hD12 hD2 (fun x hx y hy => by
      rw [← heq, List.mem_reverse] at hx hy
      rw [List.length_reverse]
      exact hbox x hx y hy)
  rw [← heq] at hrev
  simpa using hrev.reverse

/-- **4-piece segments where BOTH `F1` and `F2` are large** (`d2sq ≤ D |F1|` and
`d2sq ≤ D |F2|`), for `sZoom` (`D = 44`). -/
theorem seg_join4_box {A F1 F2 B : List Cell} {u1 v1 u2 v2 u3 v3 : Cell} {C1 C2 D : ℕ}
    (gA : SegB D A) (g1 : SegB D F1) (g2 : SegB D F2) (gB : SegB D B)
    (sA : SufB C1 A) (p1 : PreB 15 F1) (s1 : SufB 15 F1) (p2 : PreB 15 F2) (s2 : SufB 15 F2)
    (pB : PreB C2 B) (hch : (A ++ F1 ++ F2 ++ B).IsChain Adj)
    (hu1 : A.getLast? = some u1) (hv1 : F1.head? = some v1) (h1 : Adj u1 v1)
    (hu2 : F1.getLast? = some u2) (hv2 : F2.head? = some v2) (h2 : Adj u2 v2)
    (hu3 : F2.getLast? = some u3) (hv3 : B.head? = some v3) (h3 : Adj u3 v3)
    (hD1 : C1 + 15 + 2 ≤ D) (hD12 : 32 ≤ D) (hD2 : 15 + C2 + 2 ≤ D)
    (hbox1 : ∀ x ∈ A ++ F1 ++ F2 ++ B, ∀ y ∈ A ++ F1 ++ F2 ++ B, d2sq x y ≤ D * F1.length)
    (hbox2 : ∀ x ∈ A ++ F1 ++ F2 ++ B, ∀ y ∈ A ++ F1 ++ F2 ++ B, d2sq x y ≤ D * F2.length) :
    SegB D (A ++ F1 ++ F2 ++ B) := by
  have hF1ne : F1 ≠ [] := by rintro rfl; simp at hv1
  have hch_R : (F1 ++ F2 ++ B).IsChain Adj := by
    have : (A ++ (F1 ++ F2 ++ B)).IsChain Adj := by simpa [List.append_assoc] using hch
    exact (List.isChain_append.1 this).2.1
  have gR : SegB D (F1 ++ F2 ++ B) :=
    seg_join3_box g1 g2 gB s1 p2 s2 pB hch_R hu2 hv2 h2 hu3 hv3 h3 hD12 hD2
      (fun x hx y hy => hbox2 x (by simp only [List.mem_append] at hx ⊢; tauto)
        y (by simp only [List.mem_append] at hy ⊢; tauto))
  intro S hS x y hx hy
  have hS' : S <:+: A ++ (F1 ++ F2 ++ B) := by simpa [List.append_assoc] using hS
  rcases infix_append_cases hS' with h | h | ⟨S1, S2, rfl, hs1, hs2⟩
  · exact gA S h x y hx hy
  · exact gR S h x y hx hy
  · by_cases e1 : S1 = []
    · subst e1; rw [List.nil_append] at hx hy ⊢; exact gR S2 hs2.isInfix x y hx hy
    by_cases e2 : S2 = []
    · subst e2; rw [List.append_nil] at hx hy ⊢; exact gA S1 hs1.isInfix x y hx hy
    have hs2' : S2 <+: F1 ++ (F2 ++ B) := by simpa [List.append_assoc] using hs2
    rcases List.prefix_or_prefix_of_prefix hs2' (List.prefix_append F1 (F2 ++ B)) with h | h
    · have hx1 : S1.head? = some x := by rw [← hx, List.head?_append_of_ne_nil _ e1]
      have hy2 : S2.getLast? = some y := by rw [← hy, List.getLast?_append_of_ne_nil _ e2]
      have hu1' : S1.getLast? = some u1 := by rw [suffix_getLast? hs1 e1, hu1]
      have hv1' : S2.head? = some v1 := by
        rw [prefix_head? hs2' e2, List.head?_append_of_ne_nil _ hF1ne, hv1]
      have ha := sA S1 hs1 x u1 hx1 hu1'
      have hb := p1 S2 h v1 y hv1' hy2
      have htriv := chain_d2sq (hch.infix hS) hx hy
      rw [List.length_append] at htriv ⊢
      exact d2sq_join1 ha hb h1 htriv hD1
    · have hlen : F1.length ≤ (S1 ++ S2).length := by
        have := h.length_le; simp only [List.length_append]; omega
      exact (hbox1 x (hS.subset (List.mem_of_mem_head? hx)) y
        (hS.subset (List.mem_of_getLast? hy))).trans (Nat.mul_le_mul_left D hlen)

/-! ## Tight prefix bound for `sZoom` (`split = true`) -/

/-- Combines `Z1` (`d2sq ≤ 10 n1`), `PT` (`3 * d2sq ≤ 10 n2`), two junction moves,
`PR_pre` (`d2sq ≤ 15 M`), and box diameter `d2sq ≤ 30 (n1 + n2)` to close `PreB 27`. -/
theorem num_box_szoom {x u1 v1 u2 v2 y : Cell} {n1 n2 M : ℕ}
    (h1 : d2sq x u1 ≤ 10 * n1) (h2 : 3 * d2sq v1 u2 ≤ 10 * n2)
    (hY : d2sq v2 y ≤ 15 * M) (a1 : Adj u1 v1) (a2 : Adj u2 v2)
    (hbox : d2sq x y ≤ 30 * (n1 + n2)) (htriv : d2sq x y ≤ (n1 + n2 + M - 1) ^ 2) :
    d2sq x y ≤ 27 * (n1 + n2 + M) := by
  set N := n1 + n2
  by_cases hsm : N + M ≤ 28
  · calc d2sq x y ≤ (N + M - 1) ^ 2 := htriv
      _ = (N + M - 1) * (N + M - 1) := by ring
      _ ≤ 27 * (N + M) := Nat.mul_le_mul (by omega) (by omega)
  by_cases hbig : 30 * N ≤ 27 * (N + M)
  · exact hbox.trans hbig
  · -- `N + M ≥ 29` and `27 (N + M) < 30 N` ⇒ `9 M ≤ N` and `26 ≤ N`.
    have hN : 26 ≤ N := by omega
    have hM : 9 * M ≤ N := by omega
    have h1' : 3 * (dx x u1 ^ 2 + dy x u1 ^ 2) ≤ 30 * n1 := by unfold d2sq at h1; omega
    have hcs : 3 * ((dx x u1 + dx v1 u2) ^ 2 + (dy x u1 + dy v1 u2) ^ 2) ≤ 40 * N :=
      cs2m_vec h1' h2
    set Xx := dx x u1 + dx v1 u2
    set Xy := dy x u1 + dy v1 u2
    set ux := dx u1 v1 + dx u2 v2
    set uy := dy u1 v1 + dy u2 v2
    have hu : ux ^ 2 + uy ^ 2 ≤ 4 := adj2_norm a1 a2
    have hx : dx x y ≤ (Xx + ux) + dx v2 y := by
      have := dx_tri x u1 y; have := dx_tri u1 v1 y; have := dx_tri v1 u2 y
      have := dx_tri u2 v2 y; omega
    have hy : dy x y ≤ (Xy + uy) + dy v2 y := by
      have := dy_tri x u1 y; have := dy_tri u1 v1 y; have := dy_tri v1 u2 y
      have := dy_tri u2 v2 y; omega
    have htr : d2sq x y ≤ ((Xx + ux) + dx v2 y) ^ 2 + ((Xy + uy) + dy v2 y) ^ 2 :=
      Nat.add_le_add (Nat.pow_le_pow_left hx 2) (Nat.pow_le_pow_left hy 2)
    -- `α = 9, β = 1`: `9 |X + u|² ≤ 10 (|X|² + 9 |u|²)` ⇒ `27 |X + u|² ≤ 400 N + 1080`.
    have hw := amgm_vec (ax := Xx) (ay := Xy) (bx := ux) (by' := uy) (α := 9) (β := 1)
    -- `α = 5, β = 2`: `10 |(X + u) + Y|² ≤ 14 |X + u|² + 35 |Y|²`.
    have hz := amgm_vec (ax := Xx + ux) (ay := Xy + uy) (bx := dx v2 y) (by' := dy v2 y) (α := 5) (β := 2)
    unfold d2sq at hY
    have hkey : 270 * d2sq x y ≤ 270 * (27 * (N + M)) := by nlinarith
    exact Nat.le_of_mul_le_mul_left hkey (by norm_num)

/-- Prefixes of `A ++ F1 ++ F2` for `sZoom` (`split = true`) satisfy `PreB 27`. -/
theorem pre_szoom_true {A F1 F2 : List Cell} {u1 v1 u2 v2 : Cell}
    (pA : PreB 27 A) (hA : SegLE 10 A) (p1 : PreB 15 F1) (hF1 : Diam2LE 10 3 F1)
    (p2 : PreB 15 F2) (hch : (A ++ F1 ++ F2).IsChain Adj)
    (hu1 : A.getLast? = some u1) (hv1 : F1.head? = some v1) (a1 : Adj u1 v1)
    (hu2 : F1.getLast? = some u2) (hv2 : F2.head? = some v2) (a2 : Adj u2 v2)
    (hbox : ∀ x ∈ A ++ F1 ++ F2, ∀ y ∈ A ++ F1 ++ F2, d2sq x y ≤ 30 * F1.length) :
    PreB 27 (A ++ F1 ++ F2) := by
  have hAne : A ≠ [] := by rintro rfl; simp at hu1
  have hch1 : (A ++ F1).IsChain Adj := (List.isChain_append.1 hch).1
  have hAF1 : PreB 27 (A ++ F1) := pre_after_end pA hA p1 hch1 hu1 hv1 a1 (by omega)
  intro S hS x y hx hy
  rcases List.prefix_or_prefix_of_prefix hS (List.prefix_append (A ++ F1) F2) with h | h
  · exact hAF1 S h x y hx hy
  · obtain ⟨S2, rfl⟩ := h
    have hS2 : S2 <+: F2 := (List.prefix_append_right_inj (A ++ F1)).1 hS
    by_cases e2 : S2 = []
    · subst e2; rw [List.append_nil] at hx hy ⊢
      exact hAF1 (A ++ F1) (List.prefix_refl _) x y hx hy
    · have hxA : A.head? = some x := by
        rw [← hx, List.append_assoc, List.head?_append_of_ne_nil _ hAne]
      have hy2 : S2.getLast? = some y := by rw [← hy, List.getLast?_append_of_ne_nil _ e2]
      have hv2' : S2.head? = some v2 := by rw [prefix_head? hS2 e2, hv2]
      have h1 := hA x u1 hxA hu1
      have h2 := hF1 v1 (List.mem_of_mem_head? hv1) u2 (List.mem_of_getLast? hu2)
      have hY := p2 S2 hS2 v2 y hv2' hy2
      have hbx : d2sq x y ≤ 30 * (A.length + F1.length) := by
        have := hbox x (hS.subset (List.mem_of_mem_head? hx)) y (hS.subset (List.mem_of_getLast? hy))
        omega
      have htriv := chain_d2sq (hch.infix hS.isInfix) hx hy
      simp only [List.length_append] at htriv ⊢
      exact num_box_szoom h1 h2 hY a1 a2 hbx htriv

end StGilbert
