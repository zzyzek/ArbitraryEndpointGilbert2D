/-
SPDX-License-Identifier: CC0-1.0
Dedicated to the public domain under CC0 1.0 Universal.
-/
import StGilbert.Narrow

/-!
# Straight runs of narrow-box paths

Block bounds (`RBP`, moves) of the tiled crinkly excursions (`excTile`) and of
the narrow path (`nCan`, `narrowPath`).

* `excTile U H` satisfies `RBP 10 28 11 0` and `NotConst (dirs _)`: every
  recursive level splices a `onePath` block (`RBP 10 16 11 5`) at its top-right
  corner `(U - 1, h1 - 1) -- (U - 2, h1 - 1)`, whose diagonal separation from
  `(0, 0)` and `(1, 0)` forces both halves of the bottom tile to turn
  (`notConst_of_diag`), keeping the boundary bounds `10` and `11` invariant
  across arbitrary recursion depth (`16 + 1 + 11 = 28`).
* `nCan U V s t` satisfies `RBP 40 40 40 40` (at most 41 cells per straight
  run): `nCore` has bound 24 when both excursions are present (and the segment
  between the top-right and bottom-left splice edges is non-constant, giving
  `24 + 1 + 11 = 36 ≤ 40`), 28 when one excursion is present (`28 + 1 + 11 = 40`),
  and 34 when neither excursion is present.
-/

namespace StGilbert.Narrow

open StGilbert.Long

/-! ## Prefixes, suffixes, infixes, and non-constancy -/

section
variable {α : Type*}

theorem const_eq_replicate {L : List α} (h : ¬ NotConst L) : ∀ x ∈ L, L = List.replicate L.length x := by
  intro x hx
  refine List.eq_replicate_iff.2 ⟨rfl, fun y hy => ?_⟩
  by_contra hne
  exact h ⟨y, hy, x, hx, hne⟩

theorem rb_prefix {p r q c : ℕ} {L L' : List α} (h : RB p r q c L) (hp : L' <+: L) : RB p r r r L' := by
  obtain ⟨a1, b1, -, -⟩ := h
  refine ⟨fun n a h' => a1 n a (h'.trans hp), fun n a h' => b1 n a (h'.trans hp.isInfix),
    fun n a h' => b1 n a (h'.isInfix.trans hp.isInfix), ?_⟩
  by_cases hn : NotConst L'
  · exact Or.inl hn
  · right
    cases hL : L' with
    | nil => simp
    | cons x l =>
      have e := const_eq_replicate hn x (by rw [hL]; simp)
      rw [← hL]
      exact b1 _ x (by rw [← e]; exact hp.isInfix)

theorem rb_suffix {p r q c : ℕ} {L L' : List α} (h : RB p r q c L) (hs : L' <:+ L) : RB r r q r L' := by
  obtain ⟨-, b1, s1, -⟩ := h
  refine ⟨fun n a h' => b1 n a (h'.isInfix.trans hs.isInfix), fun n a h' => b1 n a (h'.trans hs.isInfix),
    fun n a h' => s1 n a (h'.trans hs), ?_⟩
  by_cases hn : NotConst L'
  · exact Or.inl hn
  · right
    cases hL : L' with
    | nil => simp
    | cons x l =>
      have e := const_eq_replicate hn x (by rw [hL]; simp)
      rw [← hL]
      exact b1 _ x (by rw [← e]; exact hs.isInfix)

theorem rb_infix {p r q c : ℕ} {L L' : List α} (h : RB p r q c L) (hi : L' <:+: L) : RB r r r r L' := by
  obtain ⟨-, b1, -, -⟩ := h
  refine ⟨fun n a h' => b1 n a (h'.isInfix.trans hi), fun n a h' => b1 n a (h'.trans hi),
    fun n a h' => b1 n a (h'.isInfix.trans hi), ?_⟩
  by_cases hn : NotConst L'
  · exact Or.inl hn
  · right
    cases hL : L' with
    | nil => simp
    | cons x l =>
      have e := const_eq_replicate hn x (by rw [hL]; simp)
      rw [← hL]
      exact b1 _ x (by rw [← e]; exact hi)

theorem nodup_append_cons_eq {L1 R1 L2 R2 : List α} {x : α}
    (hnd : (L1 ++ x :: R1).Nodup) (heq : L1 ++ x :: R1 = L2 ++ x :: R2) : L1 = L2 ∧ R1 = R2 := by
  have hlen : L1.length = L2.length := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hnd2 := hnd
      rw [heq] at hnd2
      have hget := congrArg (fun L => L[L1.length]?) heq
      simp only [List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_cons_zero,
        List.getElem?_append_left hlt] at hget
      have hmem : x ∈ L2 := List.mem_of_getElem? hget.symm
      exact (List.nodup_append.1 hnd2).2.2 x hmem x (by simp) rfl
    · have hget := congrArg (fun L => L[L2.length]?) heq
      simp only [List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_cons_zero,
        List.getElem?_append_left hgt] at hget
      have hmem : x ∈ L1 := List.mem_of_getElem? hget
      exact (List.nodup_append.1 hnd).2.2 x hmem x (by simp) rfl
  obtain ⟨hL, hR⟩ := List.append_inj heq hlen
  exact ⟨hL, (List.cons.inj hR).2⟩
end

theorem dirs_prefix {P' P : List Cell} (h : P' <+: P) : dirs P' <+: dirs P := by
  obtain ⟨R, rfl⟩ := h
  by_cases h1 : P' = []
  · subst h1; simp [dirs]
  by_cases h2 : R = []
  · subst h2; simp
  obtain ⟨u, hu⟩ := getLast?_some h1
  obtain ⟨v, hv⟩ := head?_some h2
  rw [dirs_append hu hv]
  exact List.prefix_append _ _

theorem dirs_suffix {P' P : List Cell} (h : P' <:+ P) : dirs P' <:+ dirs P := by
  obtain ⟨L, rfl⟩ := h
  by_cases h1 : P' = []
  · subst h1; simp [dirs]
  by_cases h2 : L = []
  · subst h2; simp
  obtain ⟨u, hu⟩ := getLast?_some h2
  obtain ⟨v, hv⟩ := head?_some h1
  rw [dirs_append hu hv]
  exact ⟨dirs L ++ [dvec u v], by simp⟩

theorem dirs_infix {P' P : List Cell} (h : P' <:+: P) : dirs P' <:+: dirs P := by
  obtain ⟨L, R, rfl⟩ := h
  have h1 : dirs P' <+: dirs (P' ++ R) := dirs_prefix (List.prefix_append P' R)
  have h2 : dirs (P' ++ R) <:+ dirs (L ++ (P' ++ R)) := dirs_suffix (List.suffix_append L (P' ++ R))
  simpa [List.append_assoc] using h1.isInfix.trans h2.isInfix

theorem notConst_dirs_append_left {P Q : List Cell} (h : NotConst (dirs P)) : NotConst (dirs (P ++ Q)) := by
  by_cases hQ : Q = []
  · subst hQ; simpa using h
  have hP : P ≠ [] := by rintro rfl; obtain ⟨x, hx, -⟩ := h; simp [dirs] at hx
  obtain ⟨u, hu⟩ := getLast?_some hP
  obtain ⟨v, hv⟩ := head?_some hQ
  rw [dirs_append hu hv]
  exact notConst_append_left h

theorem notConst_dirs_append_right {P Q : List Cell} (h : NotConst (dirs Q)) : NotConst (dirs (P ++ Q)) := by
  by_cases hP : P = []
  · subst hP; simpa using h
  have hQ : Q ≠ [] := by rintro rfl; obtain ⟨x, hx, -⟩ := h; simp [dirs] at hx
  obtain ⟨u, hu⟩ := getLast?_some hP
  obtain ⟨v, hv⟩ := head?_some hQ
  rw [dirs_append hu hv]
  exact notConst_append_right (notConst_cons h _)

theorem notConst_dirs_reverse {Q : List Cell} (h : NotConst (dirs Q)) : NotConst (dirs Q.reverse) := by
  rw [dirs_reverse]; exact notConst_reverse (notConst_map (fun x _ y _ e => dneg_injective e) h)

theorem dirs_mem_axis : ∀ {P : List Cell}, P.IsChain Adj → ∀ d ∈ dirs P, d.1 = 0 ∨ d.2 = 0
  | [], _, _, hd => by simp [dirs] at hd
  | [_], _, _, hd => by simp [dirs] at hd
  | a :: b :: L, hch, d, hd => by
    simp only [dirs, List.mem_cons] at hd
    rcases hd with rfl | hd
    · have hab := (List.isChain_cons_cons.1 hch).1
      unfold Adj at hab
      unfold dvec
      simp only
      omega
    · exact dirs_mem_axis (List.isChain_cons_cons.1 hch).2 d hd

theorem chain_all_fst_eq : ∀ {P : List Cell} {a : Cell}, P.head? = some a →
    (∀ d ∈ dirs P, d.1 = 0) → ∀ c ∈ P, c.1 = a.1
  | [], _, hh, _, _, _ => by simp at hh
  | [x], a, hh, _, c, hc => by simp at hh hc; subst hh hc; rfl
  | x :: y :: L, a, hh, h0, c, hc => by
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    have hxy : (dvec x y).1 = 0 := h0 (dvec x y) (by simp [dirs])
    unfold dvec at hxy
    have hyx : y.1 = x.1 := by simp only at hxy; omega
    rcases List.mem_cons.1 hc with rfl | hc
    · rfl
    · have := chain_all_fst_eq (P := y :: L) rfl
        (fun d hd => h0 d (List.mem_cons_of_mem _ hd)) c hc
      omega

theorem chain_all_snd_eq : ∀ {P : List Cell} {a : Cell}, P.head? = some a →
    (∀ d ∈ dirs P, d.2 = 0) → ∀ c ∈ P, c.2 = a.2
  | [], _, hh, _, _, _ => by simp at hh
  | [x], a, hh, _, c, hc => by simp at hh hc; subst hh hc; rfl
  | x :: y :: L, a, hh, h0, c, hc => by
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    have hxy : (dvec x y).2 = 0 := h0 (dvec x y) (by simp [dirs])
    unfold dvec at hxy
    have hyx : y.2 = x.2 := by simp only at hxy; omega
    rcases List.mem_cons.1 hc with rfl | hc
    · rfl
    · have := chain_all_snd_eq (P := y :: L) rfl
        (fun d hd => h0 d (List.mem_cons_of_mem _ hd)) c hc
      omega

/-- Any adjacent chain starting at `a` that visits some cell with different
`x` and some cell with different `y` must make a turn (`NotConst (dirs P)`). -/
theorem notConst_of_mem {P : List Cell} {a p q : Cell} (hch : P.IsChain Adj)
    (hh : P.head? = some a) (hp : p ∈ P) (hq : q ∈ P) (hx : p.1 ≠ a.1) (hy : q.2 ≠ a.2) :
    NotConst (dirs P) := by
  by_contra hnc
  cases hd : dirs P with
  | nil =>
    have h1 := chain_all_fst_eq hh (fun d h => by rw [hd] at h; simp at h) p hp
    exact hx h1
  | cons d0 ds =>
    have hd0 : d0 ∈ dirs P := by rw [hd]; simp
    have hall : ∀ d ∈ dirs P, d = d0 := by
      intro d hm
      have e := const_eq_replicate hnc d0 hd0
      rw [e] at hm
      exact List.eq_of_mem_replicate hm
    rcases dirs_mem_axis hch d0 hd0 with hx0 | hy0
    · exact hx (chain_all_fst_eq hh (fun d hm => by rw [hall d hm]; exact hx0) p hp)
    · exact hy (chain_all_snd_eq hh (fun d hm => by rw [hall d hm]; exact hy0) q hq)

/-- Any adjacent chain whose endpoints differ in both coordinates must turn. -/
theorem notConst_of_diag {P : List Cell} {a b : Cell} (hch : P.IsChain Adj)
    (hh : P.head? = some a) (hl : P.getLast? = some b) (hx : b.1 ≠ a.1) (hy : b.2 ≠ a.2) :
    NotConst (dirs P) :=
  notConst_of_mem hch hh (List.mem_of_getLast? hl) (List.mem_of_getLast? hl) hx hy

/-! ## Splices -/

/-- **Splice**: the excursion between a prefix and a suffix of the path. -/
theorem splice_rbp {A B' Q : List Cell} {c c' : Cell} {p r q c0 e f : ℕ}
    (hP : RBP p r q c0 (A ++ c :: c' :: B')) (hQ : RBP e f e 0 Q) (hQn : NotConst (dirs Q))
    (hQe : Q ≠ []) :
    RBP (max p (r + 1 + e)) (max r (max f (r + 1 + e))) (max q (e + 1 + r)) 0
      (A ++ c :: (Q ++ c' :: B')) := by
  have hX : RBP p r r r (A ++ [c]) := rb_prefix hP (dirs_prefix ⟨c' :: B', by simp⟩)
  have hY : RBP r r q r (c' :: B') := rb_suffix hP (dirs_suffix ⟨A ++ [c], by simp⟩)
  obtain ⟨v, hv⟩ := head?_some hQe
  obtain ⟨w, hw⟩ := getLast?_some hQe
  have h1 := rbp_join (u := c) (v := v) (p := max p (r + 1 + e)) (r := max r (max f (r + 1 + e))) (q := e) (c := 0) hX hQ
    (by simp) hv (by omega) (by omega) (by omega) (by omega) (fun _ => by omega) le_rfl
    (fun h => absurd hQn h) (fun _ h => absurd hQn h)
  have hn1 : NotConst (dirs (A ++ [c] ++ Q)) := notConst_dirs_append_right hQn
  have h2 := rbp_join (u := w) (v := c') (p := max p (r + 1 + e)) (r := max r (max f (r + 1 + e))) (q := max q (e + 1 + r))
    (c := 0) h1 hY (by rw [List.getLast?_append_of_ne_nil _ hQe]; exact hw) rfl (by omega) (by omega)
    (by omega) le_rfl (fun h => absurd hn1 h) (by omega) (fun _ => by omega) (fun h => absurd hn1 h)
  simpa [List.append_assoc] using h2

/-- **Non-constant splice**: when both halves around the splice edge turn,
the outer prefix and suffix bounds `p` and `q` do not grow. -/
theorem splice_rbp_nc {A B' Q : List Cell} {c c' : Cell} {p r q c0 e1 f e2 : ℕ}
    (hP : RBP p r q c0 (A ++ c :: c' :: B')) (hQ : RBP e1 f e2 0 Q) (hQn : NotConst (dirs Q))
    (hQe : Q ≠ []) (hXn : NotConst (dirs (A ++ [c]))) (hYn : NotConst (dirs (c' :: B'))) :
    RBP p (max r (max f (max (r + 1 + e1) (e2 + 1 + r)))) q 0 (A ++ c :: (Q ++ c' :: B')) ∧
      NotConst (dirs (A ++ c :: (Q ++ c' :: B'))) := by
  have hX : RBP p r r r (A ++ [c]) := rb_prefix hP (dirs_prefix ⟨c' :: B', by simp⟩)
  have hY : RBP r r q r (c' :: B') := rb_suffix hP (dirs_suffix ⟨A ++ [c], by simp⟩)
  obtain ⟨v, hv⟩ := head?_some hQe
  obtain ⟨w, hw⟩ := getLast?_some hQe
  let R := max r (max f (max (r + 1 + e1) (e2 + 1 + r)))
  have h1 : RBP p R e2 0 (A ++ [c] ++ Q) :=
    rbp_join (u := c) (v := v) hX hQ (by simp) hv (by omega) (by omega) (by omega) le_rfl
      (fun h => absurd hXn h) le_rfl (fun h => absurd hQn h) (fun h => absurd hXn h)
  have hn1 : NotConst (dirs (A ++ [c] ++ Q)) := notConst_dirs_append_right hQn
  have h2 : RBP p R q 0 ((A ++ [c] ++ Q) ++ (c' :: B')) :=
    rbp_join (u := w) (v := c') h1 hY (by rw [List.getLast?_append_of_ne_nil _ hQe]; exact hw) rfl
      le_rfl (by omega) (by omega) le_rfl (fun h => absurd hn1 h) le_rfl (fun h => absurd hYn h)
      (fun h => absurd hn1 h)
  have hn2 : NotConst (dirs ((A ++ [c] ++ Q) ++ (c' :: B'))) := notConst_dirs_append_left hn1
  have heq : (A ++ [c] ++ Q) ++ (c' :: B') = A ++ c :: (Q ++ c' :: B') := by simp [List.append_assoc]
  rw [heq] at h2 hn2
  exact ⟨h2, hn2⟩

/-- Run bounds after a single splice, in either direction. -/
theorem splice_rbp_le {P Q X : List Cell} {c c' : Cell} {R e f R' : ℕ}
    (hP : RBP R R R R P) (hQ : RBP e f e 0 Q) (hQn : NotConst (dirs Q)) (hQe : Q ≠ [])
    (hdec : ∃ A B', (P = A ++ c :: c' :: B' ∧ X = A ++ c :: (Q ++ c' :: B')) ∨
      (P = A ++ c' :: c :: B' ∧ X = A ++ c' :: (Q.reverse ++ c :: B')))
    (h1 : R + 1 + e ≤ R') (h2 : f ≤ R') : RBP R' R' R' R' X := by
  obtain ⟨A, B', ⟨hP', hX⟩ | ⟨hP', hX⟩⟩ := hdec
  · rw [hP'] at hP
    rw [hX]
    exact (splice_rbp hP hQ hQn hQe).mono (by omega) (by omega) (by omega) (by omega)
  · rw [hP'] at hP
    rw [hX]
    exact (splice_rbp hP (rbp_reverse hQ) (notConst_dirs_reverse hQn) (by simpa using hQe)).mono
      (by omega) (by omega) (by omega) (by omega)

/-- Five-piece join `P0 ++ Q2 ++ M ++ Q1 ++ S0` where `Q2`, `M`, `Q1` are all
non-constant. -/
theorem rbp_five {P0 Q2 M Q1 S0 : List Cell} {R e f R' : ℕ}
    (hP0 : RBP R R R R P0) (hQ2 : RBP e f e 0 Q2) (hM : RBP R R R R M)
    (hQ1 : RBP e f e 0 Q1) (hS0 : RBP R R R R S0)
    (nP0 : P0 ≠ []) (nQ2 : Q2 ≠ []) (nM : M ≠ []) (nQ1 : Q1 ≠ []) (nS0 : S0 ≠ [])
    (ncQ2 : NotConst (dirs Q2)) (ncM : NotConst (dirs M)) (ncQ1 : NotConst (dirs Q1))
    (h1 : R + 1 + e ≤ R') (h2 : f ≤ R') :
    RBP R' R' R' R' (P0 ++ Q2 ++ M ++ Q1 ++ S0) := by
  obtain ⟨u0, hu0⟩ := getLast?_some nP0
  obtain ⟨v2, hv2⟩ := head?_some nQ2
  obtain ⟨w2, hw2⟩ := getLast?_some nQ2
  obtain ⟨uM, huM⟩ := head?_some nM
  obtain ⟨wM, hwM⟩ := getLast?_some nM
  obtain ⟨v1, hv1⟩ := head?_some nQ1
  obtain ⟨w1, hw1⟩ := getLast?_some nQ1
  obtain ⟨uS, huS⟩ := head?_some nS0
  have j1 : RBP R' R' e 0 (P0 ++ Q2) :=
    rbp_join hP0 hQ2 hu0 hv2 (by omega) (by omega) (by omega) (by omega) (fun _ => by omega)
      le_rfl (fun h => absurd ncQ2 h) (fun _ h => absurd ncQ2 h)
  have nc1 : NotConst (dirs (P0 ++ Q2)) := notConst_dirs_append_right ncQ2
  have j2 : RBP R' R' R 0 (P0 ++ Q2 ++ M) :=
    rbp_join j1 hM (by rw [List.getLast?_append_of_ne_nil _ nQ2]; exact hw2) huM
      le_rfl (by omega) (by omega) le_rfl (fun h => absurd nc1 h) le_rfl (fun h => absurd ncM h)
      (fun h => absurd nc1 h)
  have nc2 : NotConst (dirs (P0 ++ Q2 ++ M)) := notConst_dirs_append_left nc1
  have j3 : RBP R' R' e 0 (P0 ++ Q2 ++ M ++ Q1) :=
    rbp_join j2 hQ1 (by rw [List.getLast?_append_of_ne_nil _ nM]; exact hwM) hv1
      le_rfl (by omega) (by omega) le_rfl (fun h => absurd nc2 h) le_rfl (fun h => absurd ncQ1 h)
      (fun h => absurd nc2 h)
  have nc3 : NotConst (dirs (P0 ++ Q2 ++ M ++ Q1)) := notConst_dirs_append_left nc2
  have j4 : RBP R' R' R' 0 (P0 ++ Q2 ++ M ++ Q1 ++ S0) :=
    rbp_join j3 hS0 (by rw [List.getLast?_append_of_ne_nil _ nQ1]; exact hw1) huS
      le_rfl (by omega) (by omega) le_rfl (fun h => absurd nc3 h) (by omega)
      (fun _ => by omega) (fun h => absurd nc3 h)
  exact j4.mono le_rfl le_rfl le_rfl (by omega)

/-- Double splice with diagonally separated splice edges: if `P1` is obtained
from `P` by splicing `Q1` at `{u1, v1}` and `P2` is obtained from `P1` by
splicing `Q2` at `{u2, v2}`, where `u2, v2 ∉ Q1` and every `a ∈ {u1, v1}`
differs in both coordinates from every `b ∈ {u2, v2}`, then the middle piece
between the two splices turns, so the bound stays `max (R + 1 + e) f`. -/
theorem splice2_rbp_ordered {P P1 P2 Q1 Q2 : List Cell} {u1 v1 u2 v2 : Cell} {R e f R' : ℕ}
    (hP : RBP R R R R P) (hch : P.IsChain Adj) (hnd1 : P1.Nodup)
    (hQ1 : RBP e f e 0 Q1) (ncQ1 : NotConst (dirs Q1)) (nQ1 : Q1 ≠ [])
    (hQ2 : RBP e f e 0 Q2) (ncQ2 : NotConst (dirs Q2)) (nQ2 : Q2 ≠ [])
    (h1 : ∃ A1 B1, P = A1 ++ u1 :: v1 :: B1 ∧ P1 = A1 ++ u1 :: (Q1 ++ v1 :: B1))
    (h2 : ∃ A2 B2, P1 = A2 ++ u2 :: v2 :: B2 ∧ P2 = A2 ++ u2 :: (Q2 ++ v2 :: B2))
    (hnotQ1 : u2 ∉ Q1)
    (hdiag1 : v2.1 ≠ u1.1 ∧ v2.2 ≠ u1.2)
    (hdiag2 : u2.1 ≠ v1.1 ∧ u2.2 ≠ v1.2)
    (hne1 : u2 ≠ u1) (hne2 : u2 ≠ v1)
    (hR1 : R + 1 + e ≤ R') (hR2 : f ≤ R') :
    RBP R' R' R' R' P2 := by
  obtain ⟨A1, B1, hPe, hP1e⟩ := h1
  obtain ⟨A2, B2, hP1e2, hP2e⟩ := h2
  have hu2mem : u2 ∈ ((A1 ++ [u1]) ++ Q1) ++ (v1 :: B1) := by
    have : u2 ∈ P1 := by rw [hP1e2]; simp
    simpa [hP1e, List.append_assoc] using this
  rcases List.mem_append.1 hu2mem with hu2LQ | hu2R
  · rcases List.mem_append.1 hu2LQ with hu2L | hu2Q
    · -- `u2` lies in `A1 ++ [u1]`
      obtain ⟨L, R0, hLR⟩ := List.append_of_mem hu2L
      have hP1eq : L ++ u2 :: (R0 ++ Q1 ++ v1 :: B1) = A2 ++ u2 :: (v2 :: B2) := by
        calc L ++ u2 :: (R0 ++ Q1 ++ v1 :: B1)
            = (L ++ u2 :: R0) ++ Q1 ++ v1 :: B1 := by simp [List.append_assoc]
          _ = (A1 ++ [u1]) ++ Q1 ++ v1 :: B1 := by rw [← hLR]
          _ = P1 := by simp [hP1e, List.append_assoc]
          _ = A2 ++ u2 :: (v2 :: B2) := hP1e2
      have hndL : (L ++ u2 :: (R0 ++ Q1 ++ v1 :: B1)).Nodup := by
        rw [hP1eq, ← hP1e2]; exact hnd1
      obtain ⟨hA2, hB2⟩ := nodup_append_cons_eq hndL hP1eq
      have hR0ne : R0 ≠ [] := by
        rintro rfl
        have := congrArg List.getLast? hLR
        simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton,
          Option.some.injEq] at this
        exact hne1 this.symm
      cases R0 with
      | nil => exact absurd rfl hR0ne
      | cons r0 R'0 =>
        simp only [List.cons_append, List.cons.injEq] at hB2
        obtain ⟨hr0, hB2'⟩ := hB2
        subst r0
        have hPe' : P = L ++ u2 :: v2 :: R'0 ++ v1 :: B1 := by
          calc P = (A1 ++ [u1]) ++ (v1 :: B1) := by simp [hPe, List.append_assoc]
            _ = (L ++ u2 :: v2 :: R'0) ++ (v1 :: B1) := by rw [hLR]
            _ = L ++ u2 :: v2 :: R'0 ++ v1 :: B1 := by simp [List.append_assoc]
        have hP2' : P2 = (L ++ [u2]) ++ Q2 ++ (v2 :: R'0) ++ Q1 ++ (v1 :: B1) := by
          rw [hP2e, ← hA2, ← hB2']; simp [List.append_assoc]
        have hM_inf : (v2 :: R'0) <:+: P := ⟨L ++ [u2], v1 :: B1, by rw [hPe']; simp [List.append_assoc]⟩
        have hM_last : (v2 :: R'0).getLast? = some u1 := by
          have := congrArg List.getLast? hLR
          simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
            List.getLast?_singleton, List.getLast?_cons_cons] at this
          exact this.symm
        have ncM : NotConst (dirs (v2 :: R'0)) :=
          notConst_of_diag (hch.infix hM_inf) rfl hM_last (Ne.symm hdiag1.1) (Ne.symm hdiag1.2)
        rw [hP2']
        exact rbp_five
          (rb_infix hP (dirs_infix ⟨[], v2 :: R'0 ++ v1 :: B1, by rw [hPe']; simp [List.append_assoc]⟩))
          hQ2 (rb_infix hP (dirs_infix hM_inf)) hQ1
          (rb_infix hP (dirs_infix ⟨L ++ u2 :: v2 :: R'0, [], by rw [hPe']; simp [List.append_assoc]⟩))
          (by simp) nQ2 (List.cons_ne_nil _ _) nQ1 (List.cons_ne_nil _ _) ncQ2 ncM ncQ1 hR1 hR2
    · exact absurd hu2Q hnotQ1
  · -- `u2` lies in `v1 :: B1`
    obtain ⟨L, R0, hLR⟩ := List.append_of_mem hu2R
    have hP1eq : (A1 ++ [u1] ++ Q1 ++ L) ++ u2 :: R0 = A2 ++ u2 :: (v2 :: B2) := by
      calc (A1 ++ [u1] ++ Q1 ++ L) ++ u2 :: R0
          = (A1 ++ [u1]) ++ Q1 ++ (L ++ u2 :: R0) := by simp [List.append_assoc]
        _ = (A1 ++ [u1]) ++ Q1 ++ (v1 :: B1) := by rw [← hLR]
        _ = P1 := by simp [hP1e, List.append_assoc]
        _ = A2 ++ u2 :: (v2 :: B2) := hP1e2
    have hndL : ((A1 ++ [u1] ++ Q1 ++ L) ++ u2 :: R0).Nodup := by
      rw [hP1eq, ← hP1e2]; exact hnd1
    obtain ⟨hA2, hB2⟩ := nodup_append_cons_eq hndL hP1eq
    have hLne : L ≠ [] := by
      rintro rfl
      simp only [List.nil_append, List.cons.injEq] at hLR
      exact hne2 hLR.1.symm
    have hPe' : P = (A1 ++ [u1]) ++ (L ++ [u2]) ++ (v2 :: B2) := by
      calc P = (A1 ++ [u1]) ++ (v1 :: B1) := by simp [hPe, List.append_assoc]
        _ = (A1 ++ [u1]) ++ (L ++ u2 :: R0) := by rw [hLR]
        _ = (A1 ++ [u1]) ++ (L ++ u2 :: v2 :: B2) := by rw [hB2]
        _ = (A1 ++ [u1]) ++ (L ++ [u2]) ++ (v2 :: B2) := by simp [List.append_assoc]
    have hP2' : P2 = (A1 ++ [u1]) ++ Q1 ++ (L ++ [u2]) ++ Q2 ++ (v2 :: B2) := by
      rw [hP2e, ← hA2]; simp [List.append_assoc]
    have hM_inf : (L ++ [u2]) <:+: P := ⟨A1 ++ [u1], v2 :: B2, hPe'.symm⟩
    have hM_head : (L ++ [u2]).head? = some v1 := by
      rw [List.head?_append_of_ne_nil _ hLne]
      have := congrArg List.head? hLR
      rw [List.head?_append_of_ne_nil _ hLne] at this
      exact this.symm
    have ncM : NotConst (dirs (L ++ [u2])) :=
      notConst_of_diag (hch.infix hM_inf) hM_head (by simp) hdiag2.1 hdiag2.2
    rw [hP2']
    exact rbp_five
      (rb_infix hP (dirs_infix ⟨[], (L ++ [u2]) ++ (v2 :: B2), by rw [hPe']; simp [List.append_assoc]⟩))
      hQ1 (rb_infix hP (dirs_infix hM_inf)) hQ2
      (rb_infix hP (dirs_infix ⟨(A1 ++ [u1]) ++ (L ++ [u2]), [], by rw [hPe']; simp [List.append_assoc]⟩))
      (by simp) nQ1 (by simp) nQ2 (List.cons_ne_nil _ _) ncQ1 ncM ncQ2 hR1 hR2

/-- Double splice in any combination of edge directions. -/
theorem splice2_rbp {P P1 P2 Q1 Q2 : List Cell} {c1 c1' c2 c2' : Cell} {R e f R' : ℕ}
    (hP : RBP R R R R P) (hch : P.IsChain Adj) (hnd1 : P1.Nodup)
    (hQ1 : RBP e f e 0 Q1) (ncQ1 : NotConst (dirs Q1)) (nQ1 : Q1 ≠ [])
    (hQ2 : RBP e f e 0 Q2) (ncQ2 : NotConst (dirs Q2)) (nQ2 : Q2 ≠ [])
    (h1 : ∃ A1 B1, (P = A1 ++ c1 :: c1' :: B1 ∧ P1 = A1 ++ c1 :: (Q1 ++ c1' :: B1)) ∨
      (P = A1 ++ c1' :: c1 :: B1 ∧ P1 = A1 ++ c1' :: (Q1.reverse ++ c1 :: B1)))
    (h2 : ∃ A2 B2, (P1 = A2 ++ c2 :: c2' :: B2 ∧ P2 = A2 ++ c2 :: (Q2 ++ c2' :: B2)) ∨
      (P1 = A2 ++ c2' :: c2 :: B2 ∧ P2 = A2 ++ c2' :: (Q2.reverse ++ c2 :: B2)))
    (hnot1 : c2 ∉ Q1) (hnot2 : c2' ∉ Q1)
    (hdiag : ∀ a, (a = c1 ∨ a = c1') → ∀ b, (b = c2 ∨ b = c2') → a.1 ≠ b.1 ∧ a.2 ≠ b.2)
    (hR1 : R + 1 + e ≤ R') (hR2 : f ≤ R') :
    RBP R' R' R' R' P2 := by
  have hQ1r := rbp_reverse hQ1
  have ncQ1r := notConst_dirs_reverse ncQ1
  have nQ1r : Q1.reverse ≠ [] := by simpa using nQ1
  have hQ2r := rbp_reverse hQ2
  have ncQ2r := notConst_dirs_reverse ncQ2
  have nQ2r : Q2.reverse ≠ [] := by simpa using nQ2
  have hnot1r : c2 ∉ Q1.reverse := by simpa using hnot1
  have hnot2r : c2' ∉ Q1.reverse := by simpa using hnot2
  obtain ⟨A1, B1, d1 | d1⟩ := h1 <;> obtain ⟨A2, B2, d2 | d2⟩ := h2
  · exact splice2_rbp_ordered hP hch hnd1 hQ1 ncQ1 nQ1 hQ2 ncQ2 nQ2 ⟨A1, B1, d1⟩ ⟨A2, B2, d2⟩
      hnot1 ⟨(hdiag c1 (Or.inl rfl) c2' (Or.inr rfl)).1.symm, (hdiag c1 (Or.inl rfl) c2' (Or.inr rfl)).2.symm⟩
      ⟨(hdiag c1' (Or.inr rfl) c2 (Or.inl rfl)).1.symm, (hdiag c1' (Or.inr rfl) c2 (Or.inl rfl)).2.symm⟩
      (fun he => (hdiag c1 (Or.inl rfl) c2 (Or.inl rfl)).1 (by rw [he]))
      (fun he => (hdiag c1' (Or.inr rfl) c2 (Or.inl rfl)).1 (by rw [he])) hR1 hR2
  · exact splice2_rbp_ordered hP hch hnd1 hQ1 ncQ1 nQ1 hQ2r ncQ2r nQ2r ⟨A1, B1, d1⟩ ⟨A2, B2, d2⟩
      hnot2 ⟨(hdiag c1 (Or.inl rfl) c2 (Or.inl rfl)).1.symm, (hdiag c1 (Or.inl rfl) c2 (Or.inl rfl)).2.symm⟩
      ⟨(hdiag c1' (Or.inr rfl) c2' (Or.inr rfl)).1.symm, (hdiag c1' (Or.inr rfl) c2' (Or.inr rfl)).2.symm⟩
      (fun he => (hdiag c1 (Or.inl rfl) c2' (Or.inr rfl)).1 (by rw [he]))
      (fun he => (hdiag c1' (Or.inr rfl) c2' (Or.inr rfl)).1 (by rw [he])) hR1 hR2
  · exact splice2_rbp_ordered hP hch hnd1 hQ1r ncQ1r nQ1r hQ2 ncQ2 nQ2 ⟨A1, B1, d1⟩ ⟨A2, B2, d2⟩
      hnot1r ⟨(hdiag c1' (Or.inr rfl) c2' (Or.inr rfl)).1.symm, (hdiag c1' (Or.inr rfl) c2' (Or.inr rfl)).2.symm⟩
      ⟨(hdiag c1 (Or.inl rfl) c2 (Or.inl rfl)).1.symm, (hdiag c1 (Or.inl rfl) c2 (Or.inl rfl)).2.symm⟩
      (fun he => (hdiag c1' (Or.inr rfl) c2 (Or.inl rfl)).1 (by rw [he]))
      (fun he => (hdiag c1 (Or.inl rfl) c2 (Or.inl rfl)).1 (by rw [he])) hR1 hR2
  · exact splice2_rbp_ordered hP hch hnd1 hQ1r ncQ1r nQ1r hQ2r ncQ2r nQ2r ⟨A1, B1, d1⟩ ⟨A2, B2, d2⟩
      hnot2r ⟨(hdiag c1' (Or.inr rfl) c2 (Or.inl rfl)).1.symm, (hdiag c1' (Or.inr rfl) c2 (Or.inl rfl)).2.symm⟩
      ⟨(hdiag c1 (Or.inl rfl) c2' (Or.inr rfl)).1.symm, (hdiag c1 (Or.inl rfl) c2' (Or.inr rfl)).2.symm⟩
      (fun he => (hdiag c1' (Or.inr rfl) c2' (Or.inr rfl)).1 (by rw [he]))
      (fun he => (hdiag c1 (Or.inl rfl) c2' (Or.inr rfl)).1 (by rw [he])) hR1 hR2

/-! ## Tiled crinkly excursions -/

theorem notConst_of_cover_boxO {U H : ℕ} {P : List Cell} (hU : 4 ≤ U) (hH : 4 ≤ H)
    (hcov : Cover (boxO U H) [((0, 0), (1, 0))] [P]) : NotConst (dirs P) := by
  have hp := hcov.path
  have hmem : ∀ p, p ∈ P ↔ (boxO U H).mem p := by simpa using hcov.2.2
  exact notConst_of_mem hp.2.2 hp.1 ((hmem (1, 0)).2 (by simp [boxO, Box.mem]; omega))
    ((hmem (0, 1)).2 (by simp [boxO, Box.mem]; omega)) (by simp) (by simp)

theorem excTileGo_rbp : ∀ (fuel U H : ℕ), 4 ≤ U → H % 2 = 0 → minExcH U ≤ H → H ≤ fuel →
    RBP 10 28 11 0 (excTileGo fuel U H) ∧ NotConst (dirs (excTileGo fuel U H))
  | 0, U, H, _, _, hm, hf => by have := (minExcH_facts U).1; omega
  | fuel + 1, U, H, hU, hev, hm, hf => by
    obtain ⟨m4, mev, m3, -, m23, mho⟩ := minExcH_facts U
    unfold excTileGo
    split_ifs with hsm
    · have hHU : H ≤ 3 * U := by unfold singleMax at hsm; omega
      obtain ⟨P, hP, hcov⟩ := onePath_spec (exc_invS hU (by omega) (by omega) hHU hev)
      rw [hP, Option.getD_some]
      have hr := onePath_runs hP
      have hnc := notConst_of_cover_boxO hU (by omega) hcov
      exact ⟨⟨hr.1, hr.2.1.mono (by omega), hr.2.2.1, Or.inl hnc⟩, hnc⟩
    · dsimp only
      have h2m : 2 * minExcH U < H := by unfold singleMax at hsm; omega
      generalize hh1 : (if H - (U + U % 2) < minExcH U then H / 2 - (H / 2) % 2 else U + U % 2) = h1
      have h1f : minExcH U ≤ h1 ∧ h1 % 2 = 0 ∧ h1 ≤ 3 * U ∧
          minExcH U ≤ H - h1 ∧ (H - h1) % 2 = 0 ∧ H - h1 ≤ fuel := by
        rw [← hh1]; split_ifs <;> omega
      obtain ⟨Pbot, hPbot, cBot⟩ := onePath_spec (exc_invS hU (by omega) (by omega) h1f.2.2.1 h1f.2.1)
      rw [hPbot, Option.getD_some]
      have rBot : RBP 10 16 11 5 Pbot := onePath_runs hPbot
      have cTop0 := excTileGo_cover fuel U (H - h1) hU h1f.2.2.2.2.1 h1f.2.2.2.1 h1f.2.2.2.2.2
      obtain ⟨rTop0, ncTop0⟩ := excTileGo_rbp fuel U (H - h1) hU h1f.2.2.2.2.1 h1f.2.2.2.1 h1f.2.2.2.2.2
      have hmTop0 : ∀ x ∈ excTileGo fuel U (H - h1),
          (boxO (fU ⟨0, h1, U, H - h1⟩ false) (fV ⟨0, h1, U, H - h1⟩ false)).mem x :=
        fun x hx => by simpa [fU, fV, boxO] using (cover1_facts cTop0).2.2 x hx
      have cTop : Cover ⟨0, h1, U, H - h1⟩ [((U - 1, h1), (U - 2, h1))]
          [(excTileGo fuel U (H - h1)).map (fto ⟨0, h1, U, H - h1⟩ (true, false) false)] := by
        have cf := Cover.frame (B := ⟨0, h1, U, H - h1⟩) (true, false) false
          (by simpa [fU, fV, boxO] using cTop0)
        simpa [fto] using cf
      have rTop : RBP 10 28 11 0 ((excTileGo fuel U (H - h1)).map (fto ⟨0, h1, U, H - h1⟩ (true, false) false)) :=
        rbp_fto rTop0 hmTop0
      have ncTop : NotConst (dirs ((excTileGo fuel U (H - h1)).map (fto ⟨0, h1, U, H - h1⟩ (true, false) false))) := by
        rw [dirs_map (fun x hx y hy => dvec_fto (hmTop0 x hx) (hmTop0 y hy))]
        exact notConst_map (fun x _ y _ e => fdir_inj _ _ e) ncTop0
      have nTop := (cover1_facts cTop).1
      have hnb := nb_corner_topR (y0 := 0) (U := U) (h := h1) (by omega) (by omega)
      simp only [Nat.zero_add] at hnb
      obtain ⟨-, A, B', ⟨hPb, hsp⟩ | ⟨hPb, hsp⟩⟩ := splice_cover (Big := boxO U H) cBot cTop
        (by intro e; rw [Prod.ext_iff] at e; simp only at e; omega)
        (by intro e; rw [Prod.ext_iff] at e; simp only at e; omega)
        (by simp only [boxO, Box.mem]; omega)
        (by intro e; rw [Prod.ext_iff] at e; simp only at e; omega)
        hnb (by unfold Adj; omega) (by unfold Adj; omega)
        (fun p => by simp only [boxO, Box.mem]; omega)
        (fun p => by simp only [boxO, Box.mem]; omega)
      · rw [hsp]
        rw [hPb] at rBot
        obtain ⟨p1, p2⟩ := path_split (hPb ▸ cBot.path)
        have ncX : NotConst (dirs (A ++ [(U - 1, h1 - 1)])) :=
          notConst_of_diag p1.2.2 p1.1 p1.2.1 (by dsimp only; omega) (by dsimp only; omega)
        have ncY : NotConst (dirs ((U - 2, h1 - 1) :: B')) :=
          notConst_of_diag p2.2.2 p2.1 p2.2.1 (by dsimp only; omega) (by dsimp only; omega)
        obtain ⟨hr, hnc⟩ := splice_rbp_nc rBot rTop ncTop nTop ncX ncY
        exact ⟨hr.mono le_rfl (by omega) le_rfl le_rfl, hnc⟩
      · rw [hsp]
        rw [hPb] at rBot
        obtain ⟨p1, p2⟩ := path_split (hPb ▸ cBot.path)
        have ncX : NotConst (dirs (A ++ [(U - 2, h1 - 1)])) :=
          notConst_of_diag p1.2.2 p1.1 p1.2.1 (by dsimp only; omega) (by dsimp only; omega)
        have ncY : NotConst (dirs ((U - 1, h1 - 1) :: B')) :=
          notConst_of_diag p2.2.2 p2.1 p2.2.1 (by dsimp only; omega) (by dsimp only; omega)
        obtain ⟨hr, hnc⟩ := splice_rbp_nc rBot (rbp_reverse rTop) (notConst_dirs_reverse ncTop)
          (by simpa using nTop) ncX ncY
        exact ⟨hr.mono le_rfl (by omega) le_rfl le_rfl, hnc⟩

theorem excTile_rbp {U H : ℕ} (hU : 4 ≤ U) (hev : H % 2 = 0) (hm : minExcH U ≤ H) :
    RBP 10 28 11 0 (excTile U H) ∧ NotConst (dirs (excTile U H)) :=
  excTileGo_rbp H U H hU hev hm le_rfl

theorem excHigh_rbp {U V y1 : ℕ} (hU : 4 ≤ U) (hev : (V - y1) % 2 = 0) (hm : minExcH U ≤ V - y1) :
    RBP 11 28 11 0 (excHigh U V y1) ∧ NotConst (dirs (excHigh U V y1)) := by
  obtain ⟨hr, hnc⟩ := excTile_rbp hU hev hm
  have hm' : ∀ x ∈ excTile U (V - y1),
      (boxO (fU ⟨0, y1, U, V - y1⟩ false) (fV ⟨0, y1, U, V - y1⟩ false)).mem x :=
    fun x hx => by simpa [fU, fV, boxO] using (cover1_facts (excTile_cover hU hev hm)).2.2 x hx
  refine ⟨(rbp_fto hr hm').mono (by omega) le_rfl le_rfl le_rfl, ?_⟩
  unfold excHigh
  rw [dirs_map (fun x hx y hy => dvec_fto (hm' x hx) (hm' y hy))]
  exact notConst_map (fun x _ y _ e => fdir_inj _ _ e) hnc

theorem excLow_rbp {U y0 : ℕ} (hU : 4 ≤ U) (hev : y0 % 2 = 0) (hm : minExcH U ≤ y0) :
    RBP 11 28 11 0 (excLow U y0) ∧ NotConst (dirs (excLow U y0)) := by
  obtain ⟨hr, hnc⟩ := excTile_rbp hU hev hm
  have hm' : ∀ x ∈ excTile U y0,
      (boxO (fU (boxO U y0) false) (fV (boxO U y0) false)).mem x :=
    fun x hx => by simpa [fU, fV, boxO] using (cover1_facts (excTile_cover hU hev hm)).2.2 x hx
  refine ⟨(rbp_fto hr hm').mono (by omega) le_rfl le_rfl le_rfl, ?_⟩
  unfold excLow
  rw [dirs_map (fun x hx y hy => dvec_fto (hm' x hx) (hm' y hy))]
  exact notConst_map (fun x _ y _ e => fdir_inj _ _ e) hnc

/-! ## The narrow path -/

set_option maxHeartbeats 2000000 in
/-- **Runs of the narrow path** (frame `U × V`, `4 ≤ U ≤ 19`): every block
of equal moves has at most 40 moves (41 cells). -/
theorem nCan_facts {U V : ℕ} {s t : Cell} (hU : 4 ≤ U) (hU19 : U ≤ 19) (hV : 10 ≤ V)
    (hs : (boxO U V).mem s) (ht : (boxO U V).mem t) (hst : s ≠ t) (hc : Compat (boxO U V) s t)
    (hle : s.2 ≤ t.2) : RBP 40 40 40 40 (nCan U V s t) := by
  obtain ⟨f1, f2, f3, -, f4, f5, f6, f7, -⟩ := ny_facts U V s t
  have hs' := hs
  have ht' := ht
  simp only [boxO, Box.mem] at hs' ht'
  have f5' := f5 (by omega)
  obtain ⟨core, coreR⟩ := nCore_facts hU hV hs ht hst hc hle
  have coreR' := coreR hU19
  unfold nCan
  dsimp only
  by_cases h1 : ny1 U V t < V <;> by_cases h0 : 0 < ny0 U s
  · -- Both excursions: `coreBound = 24`, middle segment turns, bound `24 + 1 + 11 = 36 ≤ 40`
    simp only [h1, h0, ↓reduceIte]
    have hcb : coreBound U V s t = 24 := by unfold coreBound; simp [h0, h1]
    rw [hcb] at coreR'
    obtain ⟨g1, g2, -⟩ := f7 h1
    obtain ⟨l1, l2, -⟩ := f3 h0
    have hh : 2 ≤ ny1 U V t - ny0 U s := by omega
    have hnb := nb_corner_topR (y0 := ny0 U s) (U := U) (by omega) hh
    rw [show ny0 U s + (ny1 U V t - ny0 U s) - 1 = ny1 U V t - 1 by omega,
      show ny0 U s + (ny1 U V t - ny0 U s) - 2 = ny1 U V t - 2 by omega] at hnb
    have cQ1 := excHigh_cover hU f4 g1
    obtain ⟨rQ1, ncQ1⟩ := excHigh_rbp hU f4 g1
    obtain ⟨upC, dec1⟩ := splice_cover (Big := ⟨0, ny0 U s, U, V - ny0 U s⟩) core cQ1
      (by intro h; rw [Prod.ext_iff] at h; simp only at h; omega)
      (by intro h; rw [Prod.ext_iff] at h; simp only at h; omega)
      (by simp only [Box.mem]; omega)
      (by intro h; rw [Prod.ext_iff] at h; simp only at h; omega)
      hnb (by unfold Adj; omega) (by unfold Adj; omega)
      (fun p => by simp only [Box.mem]; omega) (fun p => by simp only [Box.mem]; omega)
    have cQ2 := excLow_cover hU f1 l1
    obtain ⟨rQ2, ncQ2⟩ := excLow_rbp hU f1 l1
    obtain ⟨-, dec2⟩ := splice_cover (Big := boxO U V) (d := (0, ny0 U s + 1)) upC cQ2
      (by intro h; rw [Prod.ext_iff] at h; simp only at h; omega)
      (by intro h; rw [Prod.ext_iff] at h; simp only at h; omega)
      (by simp only [Box.mem]; omega) (by intro h; rw [Prod.ext_iff] at h; simp at h) nb_corner_bot
      (by unfold Adj; omega) (by unfold Adj; omega)
      (fun p => by simp only [boxO, Box.mem]; omega) (fun p => by simp only [Box.mem]; omega)
    have hmQ1 := (cover1_facts cQ1).2.2
    have hnot1 : (0, ny0 U s) ∉ excHigh U V (ny1 U V t) := by
      intro hm; have := hmQ1 _ hm; simp only [Box.mem] at this; omega
    have hnot2 : (1, ny0 U s) ∉ excHigh U V (ny1 U V t) := by
      intro hm; have := hmQ1 _ hm; simp only [Box.mem] at this; omega
    exact splice2_rbp coreR' (cover1_facts core).2.1 (by simpa using upC.2.1)
      rQ1 ncQ1 (cover1_facts cQ1).1 rQ2 ncQ2 (cover1_facts cQ2).1 dec1 dec2 hnot1 hnot2
      (by intro a ha b hb; rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
        exact ⟨by dsimp only; omega, by dsimp only; omega⟩) (by omega) (by omega)
  · -- Only upper excursion: `coreBound = 28`, bound `28 + 1 + 11 = 40`
    simp only [h1, h0, ↓reduceIte]
    have hcb : coreBound U V s t = 28 := by unfold coreBound; simp [h0, h1]
    rw [hcb] at coreR'
    obtain ⟨g1, g2, -⟩ := f7 h1
    have hh : 2 ≤ ny1 U V t - ny0 U s := by omega
    have hnb := nb_corner_topR (y0 := ny0 U s) (U := U) (by omega) hh
    rw [show ny0 U s + (ny1 U V t - ny0 U s) - 1 = ny1 U V t - 1 by omega,
      show ny0 U s + (ny1 U V t - ny0 U s) - 2 = ny1 U V t - 2 by omega] at hnb
    have cQ1 := excHigh_cover hU f4 g1
    obtain ⟨rQ1, ncQ1⟩ := excHigh_rbp hU f4 g1
    obtain ⟨-, dec1⟩ := splice_cover (Big := ⟨0, ny0 U s, U, V - ny0 U s⟩) core cQ1
      (by intro h; rw [Prod.ext_iff] at h; simp only at h; omega)
      (by intro h; rw [Prod.ext_iff] at h; simp only at h; omega)
      (by simp only [Box.mem]; omega)
      (by intro h; rw [Prod.ext_iff] at h; simp only at h; omega)
      hnb (by unfold Adj; omega) (by unfold Adj; omega)
      (fun p => by simp only [Box.mem]; omega) (fun p => by simp only [Box.mem]; omega)
    exact splice_rbp_le coreR' rQ1 ncQ1 (cover1_facts cQ1).1 dec1 (by omega) (by omega)
  · -- Only lower excursion: `coreBound = 28`, bound `28 + 1 + 11 = 40`
    simp only [h1, h0, ↓reduceIte]
    have hcb : coreBound U V s t = 28 := by unfold coreBound; simp [h0, h1]
    rw [hcb] at coreR'
    obtain ⟨l1, l2, -⟩ := f3 h0
    have e : ny1 U V t = V := by omega
    rw [e] at core
    have cQ2 := excLow_cover hU f1 l1
    obtain ⟨rQ2, ncQ2⟩ := excLow_rbp hU f1 l1
    obtain ⟨-, dec2⟩ := splice_cover (Big := boxO U V) (d := (0, ny0 U s + 1)) core cQ2
      (by intro h; rw [Prod.ext_iff] at h; simp only at h; omega)
      (by intro h; rw [Prod.ext_iff] at h; simp only at h; omega)
      (by simp only [Box.mem]; omega) (by intro h; rw [Prod.ext_iff] at h; simp at h) nb_corner_bot
      (by unfold Adj; omega) (by unfold Adj; omega)
      (fun p => by simp only [boxO, Box.mem]; omega) (fun p => by simp only [Box.mem]; omega)
    exact splice_rbp_le coreR' rQ2 ncQ2 (cover1_facts cQ2).1 dec2 (by omega) (by omega)
  · -- Neither excursion: `coreBound = 34 ≤ 40`
    simp only [h1, h0, ↓reduceIte]
    have hcb : coreBound U V s t = 34 := by unfold coreBound; simp [h0, h1]
    rw [hcb] at coreR'
    exact coreR'.mono (by omega) (by omega) (by omega) (by omega)

end StGilbert.Narrow
