/-
SPDX-License-Identifier: CC0-1.0
Dedicated to the public domain under CC0 1.0 Universal.
-/
import StGilbert.Runs

/-!
# Block bounds for pieces of the general construction

`RB p r q c L`: the first block of `L` has at most `p` entries, every block
at most `r`, the last block at most `q`, and `L` is not constant or has at
most `c` entries. `RBP p r q c P`: the same for the moves `dirs P` of a
path.

* `rb_join`: the bounds of `L1 ++ e :: L2` from those of `L1` and `L2` (a
  block across the junction has at most `q1 + 1 + p2` entries; a constant
  piece passes its length on to the first or last block).
* `rbp_reverse`, `rbp_map`: reversal swaps the end bounds; an isometry of
  the moves keeps all bounds.
* `rbp_box`: a path in a box with both sides at most `m + 1` has every
  block at most `m` moves.
-/

namespace StGilbert

section Blocks
variable {α : Type*}

/-- Block bounds: first block, every block, last block, constant length. -/
def RB (p r q c : ℕ) (L : List α) : Prop :=
  PreLE p L ∧ RunLE r L ∧ SufLE q L ∧ (NotConst L ∨ L.length ≤ c)

theorem PreLE.mono {k k' : ℕ} {L : List α} (h : PreLE k L) (hk : k ≤ k') : PreLE k' L :=
  fun n a hi => (h n a hi).trans hk

theorem SufLE.mono {k k' : ℕ} {L : List α} (h : SufLE k L) (hk : k ≤ k') : SufLE k' L :=
  fun n a hi => (h n a hi).trans hk

theorem RB.mono {p r q c p' r' q' c' : ℕ} {L : List α} (h : RB p r q c L) (hp : p ≤ p')
    (hr : r ≤ r') (hq : q ≤ q') (hc : c ≤ c') : RB p' r' q' c' L :=
  ⟨h.1.mono hp, h.2.1.mono hr, h.2.2.1.mono hq, h.2.2.2.imp id (fun e => e.trans hc)⟩

/-- A block across the junction of `L1 ++ L2` is a suffix block of `L1`
followed by a prefix block of `L2`. -/
theorem run_append' {k a b : ℕ} {L1 L2 : List α} (h1 : RunLE k L1) (h2 : RunLE k L2)
    (hs : SufLE a L1) (hp : PreLE b L2) (hab : a + b ≤ k) : RunLE k (L1 ++ L2) := by
  intro n x hi
  rcases infix_append_cases hi with hi | hi | ⟨r1, r2, hr, hr1, hr2⟩
  · exact h1 n x hi
  · exact h2 n x hi
  · obtain ⟨hl, e1, e2⟩ := List.append_eq_replicate_iff.1 hr.symm
    have a1 := hs r1.length x (by rw [← e1]; exact hr1)
    have a2 := hp r2.length x (by rw [← e2]; exact hr2)
    omega

/-- The first block of `L1 ++ L2` has at most `|L1| + b` entries if the
first block of `L2` has at most `b`. -/
theorem pre_append_len {b : ℕ} {L1 L2 : List α} (hp : PreLE b L2) :
    PreLE (L1.length + b) (L1 ++ L2) := by
  intro n x ⟨t, ht⟩
  rcases List.append_eq_append_iff.1 ht with ⟨a', h1, -⟩ | ⟨c', h1, h2⟩
  · have := congrArg List.length h1
    simp only [List.length_append, List.length_replicate] at this
    omega
  · obtain ⟨-, -, e2⟩ := List.append_eq_replicate_iff.1 h1.symm
    have : c'.length ≤ b := hp c'.length x ⟨t, by rw [← e2]; exact h2.symm⟩
    have hl := congrArg List.length h1
    simp only [List.length_append, List.length_replicate] at hl
    omega

/-- The last block of `L1 ++ L2` has at most `a + |L2|` entries if the
last block of `L1` has at most `a`. -/
theorem suf_append_len {a : ℕ} {L1 L2 : List α} (hs : SufLE a L1) :
    SufLE (a + L2.length) (L1 ++ L2) := by
  intro n x ⟨t, ht⟩
  rcases List.append_eq_append_iff.1 ht with ⟨a', h1, h2⟩ | ⟨c', h1, h2⟩
  · obtain ⟨-, e1, -⟩ := List.append_eq_replicate_iff.1 h2.symm
    have : a'.length ≤ a := hs a'.length x ⟨t, by rw [← e1]; exact h1.symm⟩
    have hl := congrArg List.length h2
    simp only [List.length_append, List.length_replicate] at hl
    omega
  · have := congrArg List.length h2
    simp only [List.length_append, List.length_replicate] at this
    omega

theorem notConst_append_right {L1 L2 : List α} (h : NotConst L2) : NotConst (L1 ++ L2) := by
  obtain ⟨x, hx, y, hy, hxy⟩ := h
  exact ⟨x, List.mem_append_right _ hx, y, List.mem_append_right _ hy, hxy⟩

/-- **Join**: the bounds of `L1 ++ e :: L2`. -/
theorem rb_join {p1 r1 q1 c1 p2 r2 q2 c2 p r q c : ℕ} {L1 L2 : List α} (e : α)
    (h1 : RB p1 r1 q1 c1 L1) (h2 : RB p2 r2 q2 c2 L2)
    (hr1 : r1 ≤ r) (hr2 : r2 ≤ r) (hr : q1 + 1 + p2 ≤ r)
    (hp : p1 ≤ p) (hp' : ¬ NotConst L1 → c1 + 1 + p2 ≤ p)
    (hq : q2 ≤ q) (hq' : ¬ NotConst L2 → q1 + 1 + c2 ≤ q)
    (hc : ¬ NotConst L1 → ¬ NotConst L2 → c1 + 1 + c2 ≤ c) :
    RB p r q c (L1 ++ e :: L2) := by
  obtain ⟨a1, b1, s1, n1⟩ := h1
  obtain ⟨a2, b2, s2, n2⟩ := h2
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_cases hn : NotConst L1
    · exact (pre_append a1 hn).mono hp
    · have hl : L1.length ≤ c1 := n1.resolve_left hn
      have := pre_append_len (L1 := L1) (pre_cons a2 e)
      exact this.mono (by have := hp' hn; omega)
  · exact run_append' (b1.mono hr1) (run_cons (b2.mono hr2) (a2.mono (le_refl _)) (by omega) e)
      s1 (pre_cons a2 e) (by omega)
  · by_cases hn : NotConst L2
    · exact (suf_append (suf_cons s2 hn e) (notConst_cons hn e)).mono hq
    · have hl : L2.length ≤ c2 := n2.resolve_left hn
      have := suf_append_len (L2 := e :: L2) s1
      exact this.mono (by have := hq' hn; simp only [List.length_cons]; omega)
  · by_cases hn1 : NotConst L1
    · exact Or.inl (notConst_append_left hn1)
    · by_cases hn2 : NotConst L2
      · exact Or.inl (notConst_append_right (notConst_cons hn2 e))
      · right
        have := hc hn1 hn2
        have := n1.resolve_left hn1
        have := n2.resolve_left hn2
        simp only [List.length_append, List.length_cons]
        omega

theorem rb_reverse {p r q c : ℕ} {L : List α} (h : RB p r q c L) : RB q r p c L.reverse :=
  ⟨pre_reverse h.2.2.1, run_reverse h.2.1, suf_reverse h.1,
    h.2.2.2.imp notConst_reverse (fun e => by rw [List.length_reverse]; exact e)⟩

theorem rb_map {β : Type*} {g : α → β} {p r q c : ℕ} {L : List α}
    (hg : ∀ x ∈ L, ∀ y ∈ L, g x = g y → x = y) (h : RB p r q c L) : RB p r q c (L.map g) :=
  ⟨pre_map hg h.1, run_map hg h.2.1, suf_map hg h.2.2.1,
    h.2.2.2.imp (notConst_map hg) (fun e => by rw [List.length_map]; exact e)⟩

/-- Every block bound follows from the bound on all blocks. -/
theorem rb_of_run {m : ℕ} {L : List α} (h : RunLE m L) : RB m m m m L := by
  refine ⟨fun n a hi => h n a hi.isInfix, h, fun n a hi => h n a hi.isInfix, ?_⟩
  by_cases hn : NotConst L
  · exact Or.inl hn
  · right
    cases L with
    | nil => simp
    | cons x L =>
      have hc : x :: L = List.replicate (x :: L).length x := by
        refine List.eq_replicate_iff.2 ⟨rfl, fun y hy => ?_⟩
        by_contra hne
        exact hn ⟨y, hy, x, List.mem_cons_self, hne⟩
      exact h _ x (by rw [← hc])

end Blocks

/-! ## Paths -/

/-- Block bounds of the moves of a path. -/
def RBP (p r q c : ℕ) (P : List Cell) : Prop := RB p r q c (dirs P)

theorem RBP.mono {p r q c p' r' q' c' : ℕ} {P : List Cell} (h : RBP p r q c P) (hp : p ≤ p')
    (hr : r ≤ r') (hq : q ≤ q') (hc : c ≤ c') : RBP p' r' q' c' P :=
  RB.mono h hp hr hq hc

theorem rbp_join {p1 r1 q1 c1 p2 r2 q2 c2 p r q c : ℕ} {P Q : List Cell} {u v : Cell}
    (h1 : RBP p1 r1 q1 c1 P) (h2 : RBP p2 r2 q2 c2 Q) (hu : P.getLast? = some u)
    (hv : Q.head? = some v) (hr1 : r1 ≤ r) (hr2 : r2 ≤ r) (hr : q1 + 1 + p2 ≤ r)
    (hp : p1 ≤ p) (hp' : ¬ NotConst (dirs P) → c1 + 1 + p2 ≤ p)
    (hq : q2 ≤ q) (hq' : ¬ NotConst (dirs Q) → q1 + 1 + c2 ≤ q)
    (hc : ¬ NotConst (dirs P) → ¬ NotConst (dirs Q) → c1 + 1 + c2 ≤ c) :
    RBP p r q c (P ++ Q) := by
  unfold RBP
  rw [dirs_append hu hv]
  exact rb_join _ h1 h2 hr1 hr2 hr hp hp' hq hq' hc

theorem rbp_reverse {p r q c : ℕ} {P : List Cell} (h : RBP p r q c P) : RBP q r p c P.reverse := by
  unfold RBP
  rw [dirs_reverse]
  exact rb_reverse (rb_map (fun x _ y _ e => dneg_injective e) h)

theorem rbp_map {f : Cell → Cell} {g : ℤ × ℤ → ℤ × ℤ} {p r q c : ℕ} {P : List Cell}
    (h : RBP p r q c P) (hfg : ∀ x ∈ P, ∀ y ∈ P, dvec (f x) (f y) = g (dvec x y))
    (hg : Function.Injective g) : RBP p r q c (P.map f) := by
  unfold RBP
  rw [dirs_map hfg]
  exact rb_map (fun x _ y _ e => hg e) h

theorem rbp_of_runInv {P : List Cell} (h : RunInv P) : RBP 5 11 5 0 P :=
  ⟨h.2.1, h.1, h.2.2.1, Or.inl h.2.2.2⟩

theorem rbp_translate {p r q c : ℕ} {P : List Cell} (h : RBP p r q c P) (o : Cell) :
    RBP p r q c (P.map (tr o)) :=
  rbp_map (g := id) h (fun x _ y _ => by unfold dvec tr; ext <;> simp) Function.injective_id

theorem rbp_transpose {p r q c : ℕ} {P : List Cell} (h : RBP p r q c P) :
    RBP p r q c (P.map Prod.swap) :=
  rbp_map (g := Prod.swap) h (fun _ _ _ _ => rfl) Prod.swap_injective

/-! ## Paths in small boxes -/

theorem dirs_drop : ∀ (i : ℕ) (P : List Cell), dirs (P.drop i) = (dirs P).drop i
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | i + 1, [_] => by simp [dirs]
  | i + 1, p :: q :: l => by
    rw [List.drop_succ_cons, dirs_cons_cons, List.drop_succ_cons, dirs_drop i (q :: l)]

theorem dirs_take : ∀ (k : ℕ) (P : List Cell), dirs (P.take (k + 1)) = (dirs P).take k
  | 0, [] => rfl
  | 0, [_] => rfl
  | 0, _ :: _ :: _ => rfl
  | _ + 1, [] => rfl
  | _ + 1, [_] => by simp [dirs]
  | k + 1, p :: q :: l => by
    have ih := dirs_take k (q :: l)
    simp only [List.take_succ_cons, dirs_cons_cons] at ih ⊢
    rw [ih]

theorem dirs_length : ∀ (P : List Cell), (dirs P).length = P.length - 1
  | [] => rfl
  | [_] => rfl
  | p :: q :: l => by rw [dirs_cons_cons, List.length_cons, dirs_length (q :: l)]; simp

/-- A block of `dirs P` is the moves of a contiguous piece of `P`. -/
theorem infix_dirs {L : List (ℤ × ℤ)} {P : List Cell} (h : L <:+: dirs P) (hL : L ≠ []) :
    ∃ Q, Q <:+: P ∧ dirs Q = L ∧ Q.length = L.length + 1 := by
  obtain ⟨s, t, hst⟩ := h
  · refine ⟨(P.drop s.length).take (L.length + 1), ?_, ?_, ?_⟩
    · exact (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix
    · rw [dirs_take, dirs_drop, ← hst]
      simp
    · have hl := congrArg List.length hst
      simp only [List.length_append, dirs_length] at hl
      rw [List.length_take, List.length_drop]
      have : L.length ≠ 0 := by simpa using hL
      omega

/-- A piece with `n` equal moves `a` ends at its start plus `n • a`. -/
theorem line_of_dirs : ∀ {Q : List Cell} {n : ℕ} {a : ℤ × ℤ} {x y : Cell}, Q.head? = some x →
    Q.getLast? = some y → dirs Q = List.replicate n a →
    (y.1 : ℤ) = x.1 + n * a.1 ∧ (y.2 : ℤ) = x.2 + n * a.2
  | [], _, _, _, _, h, _, _ => by simp at h
  | [z], n, a, x, y, h1, h2, h3 => by
    simp only [List.head?_cons, Option.some.injEq, List.getLast?_singleton] at h1 h2
    subst h1 h2
    have : n = 0 := by
      have := congrArg List.length h3
      simp [dirs] at this
      omega
    subst this
    simp
  | z :: w :: l, n, a, x, y, h1, h2, h3 => by
    simp only [List.head?_cons, Option.some.injEq] at h1
    subst h1
    rw [dirs_cons_cons] at h3
    cases n with
    | zero => simp at h3
    | succ n =>
      rw [List.replicate_succ] at h3
      obtain ⟨e1, e2⟩ := List.cons.inj h3
      have ih := line_of_dirs (Q := w :: l) (x := w) (y := y) rfl (by simpa using h2) e2
      unfold dvec at e1
      rw [← e1] at ih ⊢
      simp only at ih ⊢
      push_cast
      constructor <;> linarith [ih.1, ih.2]

theorem dvec_adj {x z : Cell} (h : Adj x z) :
    dvec x z = (1, 0) ∨ dvec x z = (-1, 0) ∨ dvec x z = (0, 1) ∨ dvec x z = (0, -1) := by
  unfold Adj at h
  unfold dvec
  rcases h with ⟨e1, e2 | e2⟩ | ⟨e1, e2 | e2⟩
  · left; ext <;> simp only <;> omega
  · right; left; ext <;> simp only <;> omega
  · right; right; left; ext <;> simp only <;> omega
  · right; right; right; ext <;> simp only <;> omega

/-- **Paths in small boxes**: a path in a box with both sides at most
`m + 1` has every block at most `m` moves. -/
theorem rbp_box {P : List Cell} {B : Box} {m : ℕ} (hc : P.IsChain Adj) (hB : ∀ p ∈ P, B.mem p)
    (hw : B.w ≤ m + 1) (hh : B.h ≤ m + 1) : RBP m m m m P := by
  apply rb_of_run
  intro n a hi
  by_cases hn : n = 0
  · omega
  obtain ⟨Q, hQ, hd, hl⟩ := infix_dirs hi (by simpa using hn)
  have hQc : Q.IsChain Adj := hc.infix hQ
  obtain ⟨x, z, l, rfl⟩ : ∃ x z l, Q = x :: z :: l := by
    rcases Q with _ | ⟨x, _ | ⟨z, l⟩⟩
    · simp at hl
    · simp at hl; omega
    · exact ⟨x, z, l, rfl⟩
  have hxz : Adj x z := (List.isChain_cons_cons.1 hQc).1
  have ha : dvec x z = a := by
    apply List.eq_of_mem_replicate (n := n)
    rw [← hd, dirs_cons_cons]
    exact List.mem_cons_self
  have hy := List.getLast?_eq_some_getLast (l := x :: z :: l) (by simp)
  generalize (x :: z :: l).getLast _ = y at hy
  have hline := line_of_dirs (Q := x :: z :: l) rfl hy hd
  have hxB := hB x (hQ.subset (by simp))
  have hyB := hB y (hQ.subset (List.mem_of_getLast? hy))
  unfold Box.mem at hxB hyB
  rw [← ha] at hline
  rcases dvec_adj hxz with e | e | e | e <;> rw [e] at hline <;> simp only at hline <;> omega

end StGilbert
