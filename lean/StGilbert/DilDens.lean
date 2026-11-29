/-
SPDX-License-Identifier: CC0-1.0
Dedicated to the public domain under CC0 1.0 Universal.
-/
import StGilbert.DilTwo

/-!
# Dilation of a chain of dense blocks (Euclidean)

A path cut into consecutive blocks (`FatD m C`): each block has at least
`m²` cells, any two of its cells `x`, `y` satisfy
`m · (d1(x, y) + 1) ≤ 2 · (cells of the block)`, and every segment of a block
satisfies Euclidean `SegLE C`. If any two cells of the path are at L1 distance
at most `W`, every segment `S` of the path with ends `x`, `y` satisfies
  `m · d2sq(x, y) ≤ ((2 C + 4) m + 2 (W + 1)) · |S|`  (`fatD_dil`).

With `C = 45` (`2 C + 4 = 94`), short side `u`, and `m` a fixed fraction of `u`,
the Euclidean dilation is at most `94 + 197 · (1 + aspect)`.
-/

namespace StGilbert

open Two

theorem prefix_append_cases' {α : Type*} {S Q R : List α} (h : S <+: Q ++ R) :
    S <+: Q ∨ ∃ T, S = Q ++ T ∧ T <+: R := by
  obtain ⟨t, ht⟩ := h
  rcases List.append_eq_append_iff.1 ht with ⟨a', hQ, -⟩ | ⟨c', hS, hR⟩
  · exact Or.inl ⟨a', hQ.symm⟩
  · exact Or.inr ⟨c', hS, ⟨t, hR.symm⟩⟩

theorem chain_reverse {P : List Cell} (h : P.IsChain Adj) : P.reverse.IsChain Adj :=
  List.isChain_reverse.2 (h.imp fun _ _ hpq => hpq.symm)

/-- Ends of a segment across one junction (L1). -/
theorem d1_join {x u v y : Cell} (huv : Adj u v) : d1 x y ≤ d1 x u + 1 + d1 v y := by
  have := d1_tri x u y; have := d1_tri u v y; rw [d1_adj huv] at this; omega

/-- One more than the L1 distance of the ends of `L`; `0` for `[]`. -/
def span (L : List Cell) : ℕ := if h : L = [] then 0 else d1 (L.head h) (L.getLast h) + 1

theorem span_nil : span [] = 0 := by simp [span]

theorem span_eq {L : List Cell} {x y : Cell} (hx : L.head? = some x) (hy : L.getLast? = some y) :
    span L = d1 x y + 1 := by
  have h : L ≠ [] := by rintro rfl; simp at hx
  simp only [span, h, ↓reduceDIte]
  rw [List.head?_eq_some_head h] at hx
  rw [List.getLast?_eq_some_getLast h] at hy
  simp only [Option.some.injEq] at hx hy
  rw [hx, hy]

theorem span_ends {L : List Cell} (h : L ≠ []) :
    ∃ x y, L.head? = some x ∧ L.getLast? = some y ∧ span L = d1 x y + 1 :=
  ⟨L.head h, L.getLast h, List.head?_eq_some_head h, List.getLast?_eq_some_getLast h,
    span_eq (List.head?_eq_some_head h) (List.getLast?_eq_some_getLast h)⟩

theorem span_append {A B : List Cell} (hc : (A ++ B).IsChain Adj) : span (A ++ B) ≤ span A + span B := by
  by_cases hA : A = []
  · subst hA; simp [span_nil]
  by_cases hB : B = []
  · subst hB; simp
  obtain ⟨u, v, hu, hv, huv⟩ := junction hc hA hB
  obtain ⟨x, u', hx, hu', eA⟩ := span_ends hA
  obtain ⟨v', y, hv', hy, eB⟩ := span_ends hB
  rw [hu] at hu'
  rw [hv] at hv'
  simp only [Option.some.injEq] at hu' hv'
  subst hu' hv'
  have hx' : (A ++ B).head? = some x := by rw [List.head?_append_of_ne_nil _ hA, hx]
  have hy' : (A ++ B).getLast? = some y := by rw [List.getLast?_append_of_ne_nil _ hB, hy]
  rw [span_eq hx' hy', eA, eB]
  have := d1_join (x := x) (y := y) huv
  omega

theorem span_le_W {W : ℕ} {L : List Cell} (hW : ∀ x ∈ L, ∀ y ∈ L, d1 x y ≤ W) : span L ≤ W + 1 := by
  by_cases h : L = []
  · subst h; simp [span_nil]
  obtain ⟨x, y, hx, hy, e⟩ := span_ends h
  rw [e]
  have := hW x (List.mem_of_mem_head? hx) y (List.mem_of_getLast? hy)
  omega

/-- End-to-end coordinate displacements of a list (`0` for `[]`). -/
def dxL (L : List Cell) : ℕ := if h : L = [] then 0 else dx (L.head h) (L.getLast h)
def dyL (L : List Cell) : ℕ := if h : L = [] then 0 else dy (L.head h) (L.getLast h)

theorem dxL_nil : dxL [] = 0 := by simp [dxL]
theorem dyL_nil : dyL [] = 0 := by simp [dyL]

theorem dxL_eq {L : List Cell} {x y : Cell} (hx : L.head? = some x) (hy : L.getLast? = some y) :
    dxL L = dx x y := by
  have h : L ≠ [] := by rintro rfl; simp at hx
  simp only [dxL, h, ↓reduceDIte]
  rw [List.head?_eq_some_head h] at hx; rw [List.getLast?_eq_some_getLast h] at hy
  simp only [Option.some.injEq] at hx hy; rw [hx, hy]

theorem dyL_eq {L : List Cell} {x y : Cell} (hx : L.head? = some x) (hy : L.getLast? = some y) :
    dyL L = dy x y := by
  have h : L ≠ [] := by rintro rfl; simp at hx
  simp only [dyL, h, ↓reduceDIte]
  rw [List.head?_eq_some_head h] at hx; rw [List.getLast?_eq_some_getLast h] at hy
  simp only [Option.some.injEq] at hx hy; rw [hx, hy]

theorem dxyL_sq_le_span {L : List Cell} : dxL L ^ 2 + dyL L ^ 2 ≤ span L ^ 2 := by
  by_cases h : L = []
  · subst h; simp [dxL_nil, dyL_nil, span_nil]
  · simp only [dxL, dyL, span, h, ↓reduceDIte]
    have h1 := d2sq_le_d1_sq (L.head h) (L.getLast h)
    unfold d2sq at h1
    exact h1.trans (Nat.pow_le_pow_left (Nat.le_succ _) 2)

theorem dxyL_append {A B : List Cell} (hc : (A ++ B).IsChain Adj) :
    ∃ jx jy, jx ^ 2 + jy ^ 2 ≤ 1 ∧ dxL (A ++ B) ≤ dxL A + dxL B + jx ∧ dyL (A ++ B) ≤ dyL A + dyL B + jy := by
  by_cases hA : A = []
  · subst hA; exact ⟨0, 0, by norm_num, by simp [dxL_nil], by simp [dyL_nil]⟩
  by_cases hB : B = []
  · subst hB; exact ⟨0, 0, by norm_num, by simp [dxL_nil], by simp [dyL_nil]⟩
  obtain ⟨u, v, hu, hv, huv⟩ := junction hc hA hB
  obtain ⟨x, hx⟩ := head?_some hA
  obtain ⟨y, hy⟩ := getLast?_some hB
  have hx' : (A ++ B).head? = some x := by rw [List.head?_append_of_ne_nil _ hA, hx]
  have hy' : (A ++ B).getLast? = some y := by rw [List.getLast?_append_of_ne_nil _ hB, hy]
  refine ⟨dx u v, dy u v, by simpa [d2sq] using (d2sq_adj huv).le, ?_, ?_⟩
  · rw [dxL_eq hx' hy', dxL_eq hx hu, dxL_eq hv hy]
    have := dx_tri x u y; have := dx_tri u v y; omega
  · rw [dyL_eq hx' hy', dyL_eq hx hu, dyL_eq hv hy]
    have := dy_tri x u y; have := dy_tri u v y; omega

/-- Weighted 2-junction inequality: if `m |X|² ≤ T L` and `|u|² ≤ 4` then
`m d2sq x y ≤ (T + 4 m) L`. -/
theorem d2sq_join2_m {x y : Cell} {m Xx Xy ux uy T L D : ℕ}
    (hx : dx x y ≤ Xx + ux) (hy : dy x y ≤ Xy + uy)
    (hX : m * (Xx ^ 2 + Xy ^ 2) ≤ T * L) (hu : ux ^ 2 + uy ^ 2 ≤ 4)
    (htriv : d2sq x y ≤ (L - 1) ^ 2) (hD : T + 4 * m ≤ D) : m * d2sq x y ≤ D * L := by
  rcases Nat.eq_zero_or_pos m with rfl | hmpos
  · simp
  by_cases hsm : m * (L - 1) ≤ D
  · calc m * d2sq x y ≤ m * (L - 1) ^ 2 := Nat.mul_le_mul_left m htriv
      _ = (m * (L - 1)) * (L - 1) := by ring
      _ ≤ D * L := Nat.mul_le_mul hsm (by omega)
  · have hL5 : 5 ≤ L := by
      by_contra hlt
      have h1 : L - 1 ≤ 3 := by omega
      have h2 : m * (L - 1) ≤ m * 3 := Nat.mul_le_mul_left m h1
      have h3 : m * 3 = 3 * m := Nat.mul_comm m 3
      omega
    have hTm : T + 5 * m ≤ m * L := by
      have : D + 1 ≤ m * (L - 1) := by omega
      have e : m * (L - 1) + m = m * L := by
        rw [← Nat.mul_add_one, Nat.sub_add_cancel (by omega)]
      omega
    have htr : d2sq x y ≤ (Xx + ux) ^ 2 + (Xy + uy) ^ 2 :=
      Nat.add_le_add (Nat.pow_le_pow_left hx 2) (Nat.pow_le_pow_left hy 2)
    have hdot : (m * (Xx * ux + Xy * uy)) ^ 2 ≤ 4 * m * T * L := by
      have h1 : ((Xx : ℤ) * ux + Xy * uy) ^ 2 ≤ ((Xx : ℤ) ^ 2 + Xy ^ 2) * ((ux : ℤ) ^ 2 + uy ^ 2) := by
        nlinarith [sq_nonneg ((Xx : ℤ) * uy - Xy * ux)]
      have h1' : (Xx * ux + Xy * uy) ^ 2 ≤ (Xx ^ 2 + Xy ^ 2) * (ux ^ 2 + uy ^ 2) := by
        exact_mod_cast h1
      calc (m * (Xx * ux + Xy * uy)) ^ 2 = m * m * (Xx * ux + Xy * uy) ^ 2 := by ring
        _ ≤ m * m * ((Xx ^ 2 + Xy ^ 2) * (ux ^ 2 + uy ^ 2)) := Nat.mul_le_mul_left _ h1'
        _ = (m * (Xx ^ 2 + Xy ^ 2)) * (m * (ux ^ 2 + uy ^ 2)) := by ring
        _ ≤ (T * L) * (m * 4) := Nat.mul_le_mul hX (Nat.mul_le_mul_left m hu)
        _ = 4 * m * T * L := by ring
    have hsq : (2 * (m * (Xx * ux + Xy * uy))) ^ 2 ≤ (4 * m * L - 4 * m) ^ 2 := by
      have : ((2 * (m * (Xx * ux + Xy * uy)) : ℕ) : ℤ) ^ 2 ≤ ((4 * m * L - 4 * m : ℕ) : ℤ) ^ 2 := by
        have hd' : ((m * (Xx * ux + Xy * uy) : ℕ) : ℤ) ^ 2 ≤ 4 * (m : ℤ) * T * L := by
          exact_mod_cast hdot
        have hTm' : (T : ℤ) + 5 * m ≤ (m : ℤ) * L := by exact_mod_cast hTm
        have h4m : ((4 * m * L - 4 * m : ℕ) : ℤ) = 4 * (m : ℤ) * L - 4 * (m : ℤ) := by
          rw [Nat.cast_sub (Nat.le_mul_of_pos_right _ (by omega))]
          push_cast; ring
        rw [h4m]
        push_cast
        have hTL : (T : ℤ) * L ≤ (m : ℤ) * (L - 1) ^ 2 := by nlinarith
        nlinarith
      exact_mod_cast this
    have h2 : 2 * (m * (Xx * ux + Xy * uy)) ≤ 4 * m * L - 4 * m :=
      (Nat.pow_le_pow_iff_left (by norm_num)).1 hsq
    have hexp : m * ((Xx + ux) ^ 2 + (Xy + uy) ^ 2) =
        m * (Xx ^ 2 + Xy ^ 2) + 2 * (m * (Xx * ux + Xy * uy)) + m * (ux ^ 2 + uy ^ 2) := by ring
    have h4mu : m * (ux ^ 2 + uy ^ 2) ≤ 4 * m := by
      calc m * (ux ^ 2 + uy ^ 2) ≤ m * 4 := Nat.mul_le_mul_left m hu
        _ = 4 * m := by ring
    have h4mL : 4 * m ≤ 4 * m * L := Nat.le_mul_of_pos_right _ (by omega)
    have hTD : (T + 4 * m) * L ≤ D * L := Nat.mul_le_mul_right L hD
    have hadd : (T + 4 * m) * L = T * L + 4 * m * L := by ring
    have hmle := Nat.mul_le_mul_left m htr
    omega

/-! ## Dense blocks -/

/-- A block of a dense chain: L1 density + Euclidean segment bound `SegB C`. -/
structure BlkD (m C : ℕ) (Q : List Cell) : Prop where
  ne : Q ≠ []
  len : m * m ≤ Q.length
  dens : ∀ x ∈ Q, ∀ y ∈ Q, m * (d1 x y + 1) ≤ 2 * Q.length
  seg : SegB C Q

/-- `P` is a chain of dense blocks. -/
def FatD (m C : ℕ) (P : List Cell) : Prop :=
  ∃ Qs : List (List Cell), Qs.flatten = P ∧ ∀ Q ∈ Qs, BlkD m C Q

theorem BlkD.span_le {m C : ℕ} {Q : List Cell} (h : BlkD m C Q) : m * span Q ≤ 2 * Q.length := by
  obtain ⟨x, y, hx, hy, e⟩ := span_ends h.ne
  rw [e]
  exact h.dens x (List.mem_of_mem_head? hx) y (List.mem_of_getLast? hy)

/-- Whole blocks: `m · span ≤ 2 · length`. -/
theorem dens_flatten {m C : ℕ} : ∀ {Rs : List (List Cell)}, (∀ Q ∈ Rs, BlkD m C Q) →
    Rs.flatten.IsChain Adj → m * span Rs.flatten ≤ 2 * Rs.flatten.length
  | [], _, _ => by simp [span_nil]
  | Q :: Rs, hB, hc => by
    simp only [List.flatten_cons] at hc ⊢
    have e := span_append hc
    have hQ := (hB Q (by simp)).span_le
    have ih := dens_flatten (fun Q' h' => hB Q' (by simp [h'])) (chain_right hc)
    rw [List.length_append]
    calc m * span (Q ++ Rs.flatten) ≤ m * (span Q + span Rs.flatten) := Nat.mul_le_mul_left _ e
      _ ≤ _ := by rw [Nat.mul_add]; omega

/-- A prefix of a chain of blocks: whole blocks, then a piece of one block. -/
theorem prefix_blocks : ∀ {Qs : List (List Cell)} {T : List Cell}, T <+: Qs.flatten →
    ∃ (Rs : List (List Cell)) (T2 : List Cell), T = Rs.flatten ++ T2 ∧ (∀ Q ∈ Rs, Q ∈ Qs) ∧
      (T2 = [] ∨ ∃ Q ∈ Qs, T2 <:+: Q)
  | [], T, h => ⟨[], [], by simpa using h, by simp, Or.inl rfl⟩
  | Q :: Qs, T, h => by
    simp only [List.flatten_cons] at h
    rcases prefix_append_cases' h with h1 | ⟨T', rfl, hT'⟩
    · exact ⟨[], T, by simp, by simp, Or.inr ⟨Q, by simp, h1.isInfix⟩⟩
    · obtain ⟨Rs, T2, rfl, hR, hT2⟩ := prefix_blocks hT'
      refine ⟨Q :: Rs, T2, by simp, fun Q' h' => ?_, ?_⟩
      · simp only [List.mem_cons] at h' ⊢
        rcases h' with h' | h'
        · exact Or.inl h'
        · exact Or.inr (hR Q' h')
      · rcases hT2 with h2 | ⟨Q', hQ', h2⟩
        · exact Or.inl h2
        · exact Or.inr ⟨Q', List.mem_cons_of_mem _ hQ', h2⟩

/-- A segment of a chain of blocks: a piece of one block, whole blocks, a
piece of one block. -/
theorem infix_blocks : ∀ {Qs : List (List Cell)} {S : List Cell}, S <:+: Qs.flatten →
    ∃ (S1 : List Cell) (Rs : List (List Cell)) (S2 : List Cell), S = S1 ++ Rs.flatten ++ S2 ∧
      (∀ Q ∈ Rs, Q ∈ Qs) ∧
      (S1 = [] ∨ ∃ Q ∈ Qs, S1 <:+: Q) ∧ (S2 = [] ∨ ∃ Q ∈ Qs, S2 <:+: Q)
  | [], S, h => ⟨[], [], [], by simpa using h, by simp, Or.inl rfl, Or.inl rfl⟩
  | Q :: Qs, S, h => by
    simp only [List.flatten_cons] at h
    rcases infix_append_cases h with h1 | h1 | ⟨A, B, rfl, hA, hB⟩
    · exact ⟨S, [], [], by simp, by simp, Or.inr ⟨Q, by simp, h1⟩, Or.inl rfl⟩
    · obtain ⟨S1, Rs, S2, rfl, hR, h1, h2⟩ := infix_blocks h1
      refine ⟨S1, Rs, S2, rfl, fun Q' h' => List.mem_cons_of_mem _ (hR Q' h'), ?_, ?_⟩
      · rcases h1 with h1 | ⟨Q', hQ', h1⟩
        · exact Or.inl h1
        · exact Or.inr ⟨Q', List.mem_cons_of_mem _ hQ', h1⟩
      · rcases h2 with h2 | ⟨Q', hQ', h2⟩
        · exact Or.inl h2
        · exact Or.inr ⟨Q', List.mem_cons_of_mem _ hQ', h2⟩
    · obtain ⟨Rs, T2, rfl, hR, hT2⟩ := prefix_blocks hB
      refine ⟨A, Rs, T2, by simp, fun Q' h' => List.mem_cons_of_mem _ (hR Q' h'),
        Or.inr ⟨Q, by simp, hA.isInfix⟩, ?_⟩
      rcases hT2 with h2 | ⟨Q', hQ', h2⟩
      · exact Or.inl h2
      · exact Or.inr ⟨Q', List.mem_cons_of_mem _ hQ', h2⟩

/-- **Dilation of a chain of dense blocks (Euclidean).** -/
theorem fatD_dil {m C W : ℕ} {P : List Cell} (hF : FatD m C P) (hc : P.IsChain Adj)
    (hW : ∀ x ∈ P, ∀ y ∈ P, d1 x y ≤ W) :
    ∀ S, S <:+: P → ∀ x y, S.head? = some x → S.getLast? = some y →
      m * d2sq x y ≤ ((2 * C + 4) * m + 2 * (W + 1)) * S.length := by
  obtain ⟨Qs, rfl, hB⟩ := hF
  intro S hS x y hx hy
  have hcS : S.IsChain Adj := hc.infix hS
  have htriv := chain_d2sq hcS hx hy
  obtain ⟨S1, Rs, S2, hSe, hR, h1, h2⟩ := infix_blocks hS
  have ex := dxL_eq hx hy
  have ey := dyL_eq hx hy
  rw [hSe] at hcS ex ey
  have c12 := chain_left hcS
  obtain ⟨j1x, j1y, hj1, hdx1, hdy1⟩ := dxyL_append c12
  obtain ⟨j2x, j2y, hj2, hdx2, hdy2⟩ := dxyL_append hcS
  -- pieces of single blocks
  have piece : ∀ T, (T = [] ∨ ∃ Q ∈ Qs, T <:+: Q) → m * (dxL T ^ 2 + dyL T ^ 2) ≤ (C * m) * T.length := by
    intro T hT'
    rcases hT' with rfl | ⟨Q, hQ, hTQ⟩
    · simp [dxL_nil, dyL_nil]
    · by_cases hne : T = []
      · subst hne; simp [dxL_nil, dyL_nil]
      · obtain ⟨u, hu⟩ := head?_some hne
        obtain ⟨v, hv⟩ := getLast?_some hne
        rw [dxL_eq hu hv, dyL_eq hu hv]
        have hseg : dx u v ^ 2 + dy u v ^ 2 ≤ C * T.length := (hB Q hQ).seg T hTQ u v hu hv
        calc m * (dx u v ^ 2 + dy u v ^ 2) ≤ m * (C * T.length) := Nat.mul_le_mul_left m hseg
          _ = (C * m) * T.length := by ring
  have a1 := piece S1 h1
  have a2 := piece S2 h2
  -- whole blocks
  have hRc : Rs.flatten.IsChain Adj := chain_right c12
  have r1 := dens_flatten (fun Q hQ => hB Q (hR Q hQ)) hRc
  have r2 : span Rs.flatten ≤ W + 1 := span_le_W (fun a ha b hb => by
    have hsub : Rs.flatten ⊆ Qs.flatten := by
      intro z hz
      obtain ⟨Q, hQ, hzQ⟩ := List.mem_flatten.1 hz
      exact List.mem_flatten.2 ⟨Q, hR Q hQ, hzQ⟩
    exact hW a (hsub ha) b (hsub hb))
  have r3 : m * (dxL Rs.flatten ^ 2 + dyL Rs.flatten ^ 2) ≤ 2 * (W + 1) * Rs.flatten.length := by
    calc m * (dxL Rs.flatten ^ 2 + dyL Rs.flatten ^ 2) ≤ m * span Rs.flatten ^ 2 :=
          Nat.mul_le_mul_left m dxyL_sq_le_span
      _ = span Rs.flatten * (m * span Rs.flatten) := by ring
      _ ≤ (W + 1) * (2 * Rs.flatten.length) := Nat.mul_le_mul r2 r1
      _ = 2 * (W + 1) * Rs.flatten.length := by ring
  have hcs := cs2m_vec (cs2m_vec a1 r3) a2
  have hlen : S.length = S1.length + Rs.flatten.length + S2.length := by
    rw [hSe]; simp only [List.length_append]
  have huxy : (j1x + j2x) ^ 2 + (j1y + j2y) ^ 2 ≤ 4 := by
    have := amgm_vec (ax := j1x) (ay := j1y) (bx := j2x) (by' := j2y) (α := 1) (β := 1)
    omega
  have hdx : dx x y ≤ (dxL S1 + dxL Rs.flatten + dxL S2) + (j1x + j2x) := by omega
  have hdy : dy x y ≤ (dyL S1 + dyL Rs.flatten + dyL S2) + (j1y + j2y) := by omega
  have hT : C * m + 2 * (W + 1) + C * m = 2 * C * m + 2 * (W + 1) := by ring
  rw [hT] at hcs
  rw [hlen] at htriv ⊢
  exact d2sq_join2_m hdx hdy hcs huxy htriv (by
    have hD : (2 * C + 4) * m = 2 * C * m + 4 * m := by ring
    omega)

/-! ## Building dense chains -/

theorem BlkD.mono {m C m' C' : ℕ} {Q : List Cell} (h : BlkD m C Q) (hm : m' ≤ m) (hC : C ≤ C') :
    BlkD m' C' Q :=
  ⟨h.ne, (Nat.mul_le_mul hm hm).trans h.len,
    fun x hx y hy => (Nat.mul_le_mul_right _ hm).trans (h.dens x hx y hy), h.seg.mono hC⟩

theorem FatD.mono {m C m' C' : ℕ} {P : List Cell} (h : FatD m C P) (hm : m' ≤ m) (hC : C ≤ C') :
    FatD m' C' P := by
  obtain ⟨Qs, hQs, hB⟩ := h
  exact ⟨Qs, hQs, fun Q hQ => (hB Q hQ).mono hm hC⟩

theorem FatD.single {m C : ℕ} {Q : List Cell} (h : BlkD m C Q) : FatD m C Q :=
  ⟨[Q], by simp, fun Q' hQ' => by simp only [List.mem_singleton] at hQ'; subst hQ'; exact h⟩

theorem FatD.append {m C : ℕ} {P Q : List Cell} (hP : FatD m C P) (hQ : FatD m C Q) :
    FatD m C (P ++ Q) := by
  obtain ⟨Ps, rfl, hBP⟩ := hP
  obtain ⟨Qs, rfl, hBQ⟩ := hQ
  refine ⟨Ps ++ Qs, by simp, fun R hR => ?_⟩
  rcases List.mem_append.1 hR with h | h
  · exact hBP R h
  · exact hBQ R h

theorem BlkD.reverse {m C : ℕ} {Q : List Cell} (h : BlkD m C Q) : BlkD m C Q.reverse :=
  ⟨by simpa using h.ne, by simpa using h.len,
    fun x hx y hy => by
      rw [List.length_reverse]; exact h.dens x (List.mem_reverse.1 hx) y (List.mem_reverse.1 hy),
    h.seg.reverse⟩

theorem FatD.reverse {m C : ℕ} {P : List Cell} (h : FatD m C P) : FatD m C P.reverse := by
  obtain ⟨Qs, rfl, hB⟩ := h
  refine ⟨(Qs.map List.reverse).reverse, by rw [List.reverse_flatten], fun Q hQ => ?_⟩
  simp only [List.mem_reverse, List.mem_map] at hQ
  obtain ⟨R, hR, rfl⟩ := hQ
  exact (hB R hR).reverse

theorem BlkD.map {m C : ℕ} {f : Cell → Cell} {R : List Cell} (h : BlkD m C R)
    (hf1 : ∀ x ∈ R, ∀ y ∈ R, d1 (f x) (f y) = d1 x y)
    (hf2 : ∀ x ∈ R, ∀ y ∈ R, d2sq (f x) (f y) = d2sq x y) : BlkD m C (R.map f) := by
  refine ⟨by simpa using h.ne, by simpa using h.len, fun x hx y hy => ?_, h.seg.map hf2⟩
  simp only [List.mem_map] at hx hy
  obtain ⟨x', hx', rfl⟩ := hx
  obtain ⟨y', hy', rfl⟩ := hy
  rw [hf1 x' hx' y' hy', List.length_map]
  exact h.dens x' hx' y' hy'

theorem FatD.map {m C : ℕ} {f : Cell → Cell} {P : List Cell} (h : FatD m C P)
    (hf1 : ∀ x ∈ P, ∀ y ∈ P, d1 (f x) (f y) = d1 x y)
    (hf2 : ∀ x ∈ P, ∀ y ∈ P, d2sq (f x) (f y) = d2sq x y) : FatD m C (P.map f) := by
  obtain ⟨Qs, rfl, hB⟩ := h
  refine ⟨Qs.map (List.map f), by rw [List.map_flatten], fun Q hQ => ?_⟩
  simp only [List.mem_map] at hQ
  obtain ⟨R, hR, rfl⟩ := hQ
  exact (hB R hR).map
    (fun x hx y hy => hf1 x (List.mem_flatten.2 ⟨R, hR, hx⟩) y (List.mem_flatten.2 ⟨R, hR, hy⟩))
    (fun x hx y hy => hf2 x (List.mem_flatten.2 ⟨R, hR, hx⟩) y (List.mem_flatten.2 ⟨R, hR, hy⟩))

/-! ## Chains whose blocks have end bounds -/

/-- A chain of dense blocks each of which also has prefix and suffix bound `E`. -/
def FatDE (m C E : ℕ) (P : List Cell) : Prop :=
  ∃ Qs : List (List Cell), Qs.flatten = P ∧ ∀ Q ∈ Qs, BlkD m C Q ∧ PreB E Q ∧ SufB E Q

theorem FatDE.fatD {m C E : ℕ} {P : List Cell} (h : FatDE m C E P) : FatD m C P := by
  obtain ⟨Qs, e, hB⟩ := h
  exact ⟨Qs, e, fun Q hQ => (hB Q hQ).1⟩

theorem FatDE.single {m C E : ℕ} {Q : List Cell} (h : BlkD m C Q) (hp : PreB E Q)
    (hs : SufB E Q) : FatDE m C E Q :=
  ⟨[Q], by simp, fun Q' hQ' => by
    simp only [List.mem_singleton] at hQ'; subst hQ'; exact ⟨h, hp, hs⟩⟩

theorem FatDE.append {m C E : ℕ} {P Q : List Cell} (hP : FatDE m C E P) (hQ : FatDE m C E Q) :
    FatDE m C E (P ++ Q) := by
  obtain ⟨Ps, rfl, hBP⟩ := hP
  obtain ⟨Qs, rfl, hBQ⟩ := hQ
  refine ⟨Ps ++ Qs, by simp, fun R hR => ?_⟩
  rcases List.mem_append.1 hR with h | h
  · exact hBP R h
  · exact hBQ R h

theorem FatDE.reverse {m C E : ℕ} {P : List Cell} (h : FatDE m C E P) :
    FatDE m C E P.reverse := by
  obtain ⟨Qs, rfl, hB⟩ := h
  refine ⟨(Qs.map List.reverse).reverse, by rw [List.reverse_flatten], fun Q hQ => ?_⟩
  simp only [List.mem_reverse, List.mem_map] at hQ
  obtain ⟨R, hR, rfl⟩ := hQ
  obtain ⟨b, hp, hs⟩ := hB R hR
  exact ⟨b.reverse, hs.reverse, hp.reverse⟩

theorem FatDE.map {m C E : ℕ} {f : Cell → Cell} {P : List Cell} (h : FatDE m C E P)
    (hf1 : ∀ x ∈ P, ∀ y ∈ P, d1 (f x) (f y) = d1 x y)
    (hf2 : ∀ x ∈ P, ∀ y ∈ P, d2sq (f x) (f y) = d2sq x y) : FatDE m C E (P.map f) := by
  obtain ⟨Qs, rfl, hB⟩ := h
  refine ⟨Qs.map (List.map f), by rw [List.map_flatten], fun Q hQ => ?_⟩
  simp only [List.mem_map] at hQ
  obtain ⟨R, hR, rfl⟩ := hQ
  have hf1R : ∀ x ∈ R, ∀ y ∈ R, d1 (f x) (f y) = d1 x y := fun x hx y hy =>
    hf1 x (List.mem_flatten.2 ⟨R, hR, hx⟩) y (List.mem_flatten.2 ⟨R, hR, hy⟩)
  have hf2R : ∀ x ∈ R, ∀ y ∈ R, d2sq (f x) (f y) = d2sq x y := fun x hx y hy =>
    hf2 x (List.mem_flatten.2 ⟨R, hR, hx⟩) y (List.mem_flatten.2 ⟨R, hR, hy⟩)
  obtain ⟨b, hp, hs⟩ := hB R hR
  exact ⟨b.map hf1R hf2R, hp.map hf2R, hs.map hf2R⟩

/-- Merge a path `Z` (a two-path piece) into the first block of `P`. -/
theorem FatD.merge_left {c m C E CZ C' DZ : ℕ} {Z P : List Cell} (hF : FatDE c C E P)
    (hP : P ≠ []) (hZ : Z ≠ []) (hZd : ∀ x ∈ Z, ∀ y ∈ Z, d1 x y ≤ DZ) (hZs : SegB C Z)
    (hZe : SufB CZ Z) (hc : (Z ++ P).IsChain Adj) (hmz : m * (DZ + 1 + 2 * c) ≤ 2 * (c * c))
    (hCC : C ≤ C') (hD : CZ + E + 2 ≤ C') : FatD m C' (Z ++ P) := by
  obtain ⟨Qs, rfl, hB⟩ := hF
  cases Qs with
  | nil => simp at hP
  | cons Q1 rest =>
    obtain ⟨h1, hp1, -⟩ := hB Q1 (by simp)
    have hR : ∀ Q ∈ rest, BlkD c C Q := fun Q hQ => (hB Q (by simp [hQ])).1
    simp only [List.flatten_cons] at hc ⊢
    have hc1 : (Z ++ Q1).IsChain Adj := by rw [← List.append_assoc] at hc; exact chain_left hc
    obtain ⟨u, v, hu, hv, huv⟩ := junction hc1 hZ h1.ne
    have huZ : u ∈ Z := List.mem_of_getLast? hu
    have hvQ : v ∈ Q1 := List.mem_of_mem_head? hv
    have hmc : m ≤ c := by
      by_contra hlt
      have hlt' : c + 1 ≤ m := by omega
      have : (c + 1) * (1 + 2 * c) ≤ m * (DZ + 1 + 2 * c) := Nat.mul_le_mul hlt' (by omega)
      nlinarith
    have hl1 := h1.len
    have hZQ : m * (DZ + 1) ≤ 2 * Q1.length := by nlinarith
    refine ⟨(Z ++ Q1) :: rest, by simp, fun Q hQ => ?_⟩
    simp only [List.mem_cons] at hQ
    rcases hQ with rfl | hQ
    · refine ⟨by simp [hZ], ?_, ?_, ?_⟩
      · simp only [List.length_append]; nlinarith
      · have cross : ∀ x ∈ Z, ∀ y ∈ Q1, m * (d1 x y + 1) ≤ 2 * Q1.length := fun x hx y hy => by
          have e1 := d1_join (x := x) (y := y) huv
          have e2 := hZd x hx u huZ
          have e3 := h1.dens v hvQ y hy
          have hd : d1 x y + 1 ≤ (DZ + 1) + (d1 v y + 1) := by omega
          rcases Nat.eq_zero_or_pos c with hc0 | hcpos
          · have : m = 0 := by omega
            simp [this]
          · have h5 : m * (DZ + 1) + 2 * m * c ≤ 2 * (c * c) := by nlinarith
            have key : c * (m * (d1 x y + 1)) ≤ c * (2 * Q1.length) := by
              have A : (c : ℤ) * ((m : ℤ) * (DZ + 1) + 2 * m * c) ≤ c * (2 * (c * c)) := by
                have : ((m * (DZ + 1) + 2 * m * c : ℕ) : ℤ) ≤ ((2 * (c * c) : ℕ) : ℤ) := by
                  exact_mod_cast h5
                push_cast at this
                exact mul_le_mul_of_nonneg_left this (by positivity)
              have B : 0 ≤ (2 * ((Q1.length : ℤ) - c * c)) * ((c : ℤ) - m) := by
                apply mul_nonneg
                · have : ((c * c : ℕ) : ℤ) ≤ (Q1.length : ℤ) := by exact_mod_cast hl1
                  push_cast at this; linarith
                · have : (m : ℤ) ≤ c := by exact_mod_cast hmc
                  linarith
              have C1 : ((m * (d1 x y + 1) : ℕ) : ℤ) ≤ (m : ℤ) * ((DZ + 1) + (d1 v y + 1)) := by
                push_cast
                exact mul_le_mul_of_nonneg_left (by exact_mod_cast hd) (by positivity)
              have C2 : ((c * (d1 v y + 1) : ℕ) : ℤ) ≤ ((2 * Q1.length : ℕ) : ℤ) := by
                exact_mod_cast e3
              push_cast at C1 C2
              have : (c : ℤ) * ((m : ℤ) * ((d1 x y : ℤ) + 1)) ≤ (c : ℤ) * (2 * (Q1.length : ℤ)) := by
                nlinarith
              exact_mod_cast this
            exact Nat.le_of_mul_le_mul_left key hcpos
        intro x hx y hy
        simp only [List.length_append]
        rcases List.mem_append.1 hx with hx | hx <;> rcases List.mem_append.1 hy with hy | hy
        · have := hZd x hx y hy
          have : m * (d1 x y + 1) ≤ m * (DZ + 1) := Nat.mul_le_mul_left _ (by omega)
          omega
        · have := cross x hx y hy; omega
        · rw [d1_comm]; have := cross y hy x hx; omega
        · have := h1.dens x hx y hy
          have : m * (d1 x y + 1) ≤ c * (d1 x y + 1) := Nat.mul_le_mul_right _ hmc
          omega
      · exact seg_join (hZs.mono hCC) (h1.seg.mono hCC) hZe hp1 hc1 hu hv huv hD
    · exact (hR Q hQ).mono hmc hCC

/-- Merge a path `Z` into the last block of `P`. -/
theorem FatD.merge_right {c m C E CZ C' DZ : ℕ} {Z P : List Cell} (hF : FatDE c C E P)
    (hP : P ≠ []) (hZ : Z ≠ []) (hZd : ∀ x ∈ Z, ∀ y ∈ Z, d1 x y ≤ DZ) (hZs : SegB C Z)
    (hZe : PreB CZ Z) (hc : (P ++ Z).IsChain Adj) (hmz : m * (DZ + 1 + 2 * c) ≤ 2 * (c * c))
    (hCC : C ≤ C') (hD : CZ + E + 2 ≤ C') : FatD m C' (P ++ Z) := by
  have hc' : (Z.reverse ++ P.reverse).IsChain Adj := by
    rw [← List.reverse_append]; exact chain_reverse hc
  have h := FatD.merge_left hF.reverse (by simpa using hP) (by simpa using hZ)
    (fun x hx y hy => hZd x (List.mem_reverse.1 hx) y (List.mem_reverse.1 hy)) hZs.reverse
    hZe.reverse hc' hmz hCC hD
  have := h.reverse
  rwa [List.reverse_append, List.reverse_reverse, List.reverse_reverse] at this

/-- A path covering a box with both sides at least `m`, as a dense block. -/
theorem blkD_of_cover {m C : ℕ} {B : Box} {a b : Cell} {P : List Cell} (hc : Cover B [(a, b)] [P])
    (hs : SegB C P) (hw : m ≤ B.w) (hh : m ≤ B.h) : BlkD m C P := by
  obtain ⟨hne, -, hm⟩ := cover1_facts hc
  have hl := cover_length hc
  refine ⟨hne, by rw [hl]; exact Nat.mul_le_mul hw hh, fun x hx y hy => ?_, hs⟩
  have := d1_box (hm x hx) (hm y hy)
  rw [hl]
  calc m * (d1 x y + 1) ≤ m * (B.w + B.h) := Nat.mul_le_mul_left _ this
    _ ≤ 2 * (B.w * B.h) := by nlinarith

end StGilbert
