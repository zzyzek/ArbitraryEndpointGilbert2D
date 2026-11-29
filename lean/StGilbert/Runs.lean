/-
SPDX-License-Identifier: CC0-1.0
Dedicated to the public domain under CC0 1.0 Universal.
-/
import StGilbert.Corner

/-!
# Straight runs of the corner construction

The moves of a path are the differences of consecutive cells (`dirs`). A
straight run of `n + 1` cells is a block of `n` equal consecutive moves.

`RunInv P`: every block of equal moves of `P` has at most 19 moves (runs of at
most 20 cells), the first and the last block at most 9 moves (10 cells), and
`P` has two different moves (it is not one straight line). Every stored leaf
piece satisfies the invariant (kernel check), and the invariant survives
joining two paths through a junction, reversal, translation, transposition
and mirroring. Main theorem: `stPath_runs`.
-/

namespace StGilbert

/-! ## Blocks of equal entries -/

section Blocks
variable {α β : Type*}

/-- Every block of equal consecutive entries of `L` has at most `k` entries. -/
def RunLE (k : ℕ) (L : List α) : Prop := ∀ n a, List.replicate n a <:+: L → n ≤ k

/-- The first block of `L` has at most `k` entries. -/
def PreLE (k : ℕ) (L : List α) : Prop := ∀ n a, List.replicate n a <+: L → n ≤ k

/-- The last block of `L` has at most `k` entries. -/
def SufLE (k : ℕ) (L : List α) : Prop := ∀ n a, List.replicate n a <:+ L → n ≤ k

/-- `L` has two different entries. -/
def NotConst (L : List α) : Prop := ∃ x ∈ L, ∃ y ∈ L, x ≠ y

theorem not_notConst_of_sub {L : List α} {n : ℕ} {a : α} (h : L ⊆ List.replicate n a)
    (hn : NotConst L) : False := by
  obtain ⟨x, hx, y, hy, hxy⟩ := hn
  exact hxy ((List.eq_of_mem_replicate (h hx)).trans (List.eq_of_mem_replicate (h hy)).symm)

theorem infix_append_cases {r L1 L2 : List α} (h : r <:+: L1 ++ L2) :
    r <:+: L1 ∨ r <:+: L2 ∨ ∃ r1 r2, r = r1 ++ r2 ∧ r1 <:+ L1 ∧ r2 <+: L2 := by
  obtain ⟨s, t, hst⟩ := h
  rcases List.append_eq_append_iff.1 hst with ⟨as, h1, -⟩ | ⟨bs, h1, h2⟩
  · exact Or.inl ⟨s, as, h1.symm⟩
  · rcases List.append_eq_append_iff.1 h1 with ⟨cs, h3, h4⟩ | ⟨cs, h3, h4⟩
    · exact Or.inr (Or.inr ⟨cs, bs, h4, ⟨s, h3.symm⟩, ⟨t, h2.symm⟩⟩)
    · refine Or.inr (Or.inl ⟨cs, t, ?_⟩)
      rw [h2, h4]

theorem pre_cons {k : ℕ} {L : List α} (h : PreLE k L) (e : α) : PreLE (k + 1) (e :: L) := by
  intro n a hp
  rcases List.prefix_cons_iff.1 hp with h0 | ⟨t, ht, htL⟩
  · have := congrArg List.length h0; simp at this; omega
  · cases n with
    | zero => omega
    | succ n =>
      rw [List.replicate_succ] at ht
      have ht' := (List.cons.inj ht).2
      rw [← ht'] at htL
      have := h n a htL
      omega

theorem run_cons {k r : ℕ} {L : List α} (h : RunLE k L) (hp : PreLE r L) (hk : r + 1 ≤ k)
    (e : α) : RunLE k (e :: L) := by
  intro n a hi
  rcases List.infix_cons_iff.1 hi with hp' | hi'
  · have := pre_cons hp e n a hp'; omega
  · exact h n a hi'

theorem notConst_cons {L : List α} (h : NotConst L) (e : α) : NotConst (e :: L) := by
  obtain ⟨x, hx, y, hy, hxy⟩ := h
  exact ⟨x, List.mem_cons_of_mem _ hx, y, List.mem_cons_of_mem _ hy, hxy⟩

theorem notConst_append_left {L1 L2 : List α} (h : NotConst L1) : NotConst (L1 ++ L2) := by
  obtain ⟨x, hx, y, hy, hxy⟩ := h
  exact ⟨x, List.mem_append_left _ hx, y, List.mem_append_left _ hy, hxy⟩

theorem suf_cons {k : ℕ} {L : List α} (h : SufLE k L) (hn : NotConst L) (e : α) :
    SufLE k (e :: L) := by
  intro n a hs
  rcases List.suffix_cons_iff.1 hs with heq | hs'
  · exfalso
    refine not_notConst_of_sub (n := n) (a := a) ?_ hn
    intro x hx; rw [heq]; exact List.mem_cons_of_mem _ hx
  · exact h n a hs'

theorem pre_append {k : ℕ} {L1 L2 : List α} (hp : PreLE k L1) (hn : NotConst L1) :
    PreLE k (L1 ++ L2) := by
  intro n a h
  rcases List.prefix_or_prefix_of_prefix h (List.prefix_append L1 L2) with h1 | h1
  · exact hp n a h1
  · exact (not_notConst_of_sub h1.subset hn).elim

theorem suf_append {k : ℕ} {L1 L2 : List α} (hs : SufLE k L2) (hn : NotConst L2) :
    SufLE k (L1 ++ L2) := by
  intro n a h
  rcases List.suffix_or_suffix_of_suffix h (List.suffix_append L1 L2) with h1 | h1
  · exact hs n a h1
  · exact (not_notConst_of_sub h1.subset hn).elim

theorem run_append {k r : ℕ} {L1 L2 : List α} (h1 : RunLE k L1) (h2 : RunLE k L2)
    (hs : SufLE r L1) (hp : PreLE (r + 1) L2) (hk : 2 * r + 1 ≤ k) : RunLE k (L1 ++ L2) := by
  intro n a hi
  rcases infix_append_cases hi with hi | hi | ⟨r1, r2, hr, hr1, hr2⟩
  · exact h1 n a hi
  · exact h2 n a hi
  · obtain ⟨hl, e1, e2⟩ := List.append_eq_replicate_iff.1 hr.symm
    have a1 := hs r1.length a (by rw [← e1]; exact hr1)
    have a2 := hp r2.length a (by rw [← e2]; exact hr2)
    omega

theorem RunLE.mono {k k' : ℕ} {L : List α} (h : RunLE k L) (hk : k ≤ k') : RunLE k' L :=
  fun n a hi => (h n a hi).trans hk

/-! ### Maps and reversal -/

theorem infix_map_inv {g : α → β} {L : List α} {r : List β} (h : r <:+: L.map g) :
    ∃ m, m <:+: L ∧ m.map g = r := by
  obtain ⟨s, t, hst⟩ := h
  rw [List.append_assoc] at hst
  obtain ⟨l1, l2, hL, -, h2⟩ := List.map_eq_append_iff.1 hst.symm
  obtain ⟨m1, m2, hl2, h3, -⟩ := List.map_eq_append_iff.1 h2
  exact ⟨m1, ⟨l1, m2, by rw [hL, hl2, List.append_assoc]⟩, h3⟩

theorem prefix_map_inv {g : α → β} {L : List α} {r : List β} (h : r <+: L.map g) :
    ∃ m, m <+: L ∧ m.map g = r := by
  obtain ⟨t, ht⟩ := h
  obtain ⟨l1, l2, hL, h1, -⟩ := List.map_eq_append_iff.1 ht.symm
  exact ⟨l1, ⟨l2, hL.symm⟩, h1⟩

theorem suffix_map_inv {g : α → β} {L : List α} {r : List β} (h : r <:+ L.map g) :
    ∃ m, m <:+ L ∧ m.map g = r := by
  obtain ⟨t, ht⟩ := h
  obtain ⟨l1, l2, hL, -, h2⟩ := List.map_eq_append_iff.1 ht.symm
  exact ⟨l2, ⟨l1, hL.symm⟩, h2⟩

/-- A list whose image under a map injective on `L` is constant is constant. -/
theorem replicate_of_map {g : α → β} {L m : List α} (hg : ∀ x ∈ L, ∀ y ∈ L, g x = g y → x = y)
    (hm : m ⊆ L) {n : ℕ} {b : β} (h : m.map g = List.replicate n b) :
    n = 0 ∨ ∃ a, m = List.replicate n a := by
  cases m with
  | nil =>
    left
    have := congrArg List.length h
    simp at this
    omega
  | cons x m' =>
    right
    refine ⟨x, List.eq_replicate_iff.2 ⟨?_, fun y hy => ?_⟩⟩
    · rw [← List.length_map g, h, List.length_replicate]
    · apply hg y (hm hy) x (hm (by simp))
      have h1 : g y ∈ (x :: m').map g := List.mem_map_of_mem hy
      have h2 : g x ∈ (x :: m').map g := List.mem_map_of_mem (by simp)
      rw [h] at h1 h2
      rw [List.eq_of_mem_replicate h1, List.eq_of_mem_replicate h2]

theorem run_map {g : α → β} {L : List α} {k : ℕ} (hg : ∀ x ∈ L, ∀ y ∈ L, g x = g y → x = y)
    (h : RunLE k L) : RunLE k (L.map g) := by
  intro n b hi
  obtain ⟨m, hm, hmg⟩ := infix_map_inv hi
  rcases replicate_of_map hg hm.subset hmg with h0 | ⟨a, ha⟩
  · omega
  · exact h n a (ha ▸ hm)

theorem pre_map {g : α → β} {L : List α} {k : ℕ} (hg : ∀ x ∈ L, ∀ y ∈ L, g x = g y → x = y)
    (h : PreLE k L) : PreLE k (L.map g) := by
  intro n b hi
  obtain ⟨m, hm, hmg⟩ := prefix_map_inv hi
  rcases replicate_of_map hg hm.subset hmg with h0 | ⟨a, ha⟩
  · omega
  · exact h n a (ha ▸ hm)

theorem suf_map {g : α → β} {L : List α} {k : ℕ} (hg : ∀ x ∈ L, ∀ y ∈ L, g x = g y → x = y)
    (h : SufLE k L) : SufLE k (L.map g) := by
  intro n b hi
  obtain ⟨m, hm, hmg⟩ := suffix_map_inv hi
  rcases replicate_of_map hg hm.subset hmg with h0 | ⟨a, ha⟩
  · omega
  · exact h n a (ha ▸ hm)

theorem notConst_map {g : α → β} {L : List α} (hg : ∀ x ∈ L, ∀ y ∈ L, g x = g y → x = y)
    (h : NotConst L) : NotConst (L.map g) := by
  obtain ⟨x, hx, y, hy, hxy⟩ := h
  exact ⟨g x, List.mem_map_of_mem hx, g y, List.mem_map_of_mem hy,
    fun he => hxy (hg x hx y hy he)⟩

theorem run_reverse {k : ℕ} {L : List α} (h : RunLE k L) : RunLE k L.reverse := by
  intro n a hi
  rw [← List.reverse_replicate] at hi
  exact h n a (List.reverse_infix.1 hi)

theorem pre_reverse {k : ℕ} {L : List α} (h : SufLE k L) : PreLE k L.reverse := by
  intro n a hi
  rw [← List.reverse_replicate] at hi
  exact h n a (List.reverse_prefix.1 hi)

theorem suf_reverse {k : ℕ} {L : List α} (h : PreLE k L) : SufLE k L.reverse := by
  intro n a hi
  rw [← List.reverse_replicate] at hi
  exact h n a (List.reverse_suffix.1 hi)

theorem notConst_reverse {L : List α} (h : NotConst L) : NotConst L.reverse := by
  obtain ⟨x, hx, y, hy, hxy⟩ := h
  exact ⟨x, List.mem_reverse.2 hx, y, List.mem_reverse.2 hy, hxy⟩

end Blocks

/-! ## Moves of a path -/

/-- The move from `p` to `q`. -/
def dvec (p q : Cell) : ℤ × ℤ := ((q.1 : ℤ) - p.1, (q.2 : ℤ) - p.2)

/-- The moves of a path. -/
def dirs : List Cell → List (ℤ × ℤ)
  | p :: q :: l => dvec p q :: dirs (q :: l)
  | _ => []

theorem dirs_cons_cons (p q : Cell) (l : List Cell) :
    dirs (p :: q :: l) = dvec p q :: dirs (q :: l) := rfl

theorem dirs_append {P Q : List Cell} {u v : Cell} (hP : P.getLast? = some u)
    (hQ : Q.head? = some v) : dirs (P ++ Q) = dirs P ++ dvec u v :: dirs Q := by
  induction P with
  | nil => simp at hP
  | cons p P ih =>
    cases P with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hP
      subst hP
      cases Q with
      | nil => simp at hQ
      | cons q Q =>
        simp only [List.head?_cons, Option.some.injEq] at hQ
        subst hQ
        rfl
    | cons q P =>
      rw [List.getLast?_cons_cons] at hP
      rw [List.cons_append, List.cons_append, dirs_cons_cons, ← List.cons_append, ih hP,
        dirs_cons_cons, List.cons_append]

theorem dirs_map {f : Cell → Cell} {g : ℤ × ℤ → ℤ × ℤ} :
    ∀ {P : List Cell}, (∀ p ∈ P, ∀ q ∈ P, dvec (f p) (f q) = g (dvec p q)) →
      dirs (P.map f) = (dirs P).map g
  | [], _ => rfl
  | [_], _ => rfl
  | p :: q :: l, h => by
    rw [List.map_cons, List.map_cons, dirs_cons_cons, ← List.map_cons, dirs_map, dirs_cons_cons,
      List.map_cons, h p (by simp) q (by simp)]
    intro x hx y hy
    exact h x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)

/-- Negated move. -/
def dneg (d : ℤ × ℤ) : ℤ × ℤ := (-d.1, -d.2)

theorem dirs_reverse : ∀ (P : List Cell), dirs P.reverse = ((dirs P).map dneg).reverse
  | [] => rfl
  | [_] => rfl
  | p :: q :: l => by
    have h1 : (p :: q :: l).reverse = (q :: l).reverse ++ [p] := List.reverse_cons
    have h2 : ((q :: l).reverse).getLast? = some q := by simp
    rw [h1, dirs_append h2 rfl, dirs_reverse (q :: l), dirs_cons_cons, List.map_cons,
      List.reverse_cons]
    congr 2
    unfold dvec dneg; ext <;> simp

/-! ## Turns of a move list -/

section Turns
variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- Number of adjacent unequal pairs (turns) in a list. -/
def turnsL : List α → ℕ
  | x :: y :: l => (if x = y then 0 else 1) + turnsL (y :: l)
  | _ => 0

theorem turnsL_cons_le (e : α) : ∀ (L : List α), turnsL L ≤ turnsL (e :: L)
  | [] => by simp [turnsL]
  | x :: l => by simp only [turnsL]; omega

theorem turnsL_append_cons (e : α) : ∀ (L1 L2 : List α),
    turnsL L1 + turnsL L2 ≤ turnsL (L1 ++ e :: L2)
  | [], L2 => by simpa [turnsL] using turnsL_cons_le e L2
  | [x], L2 => by
    simp only [List.singleton_append, turnsL, Nat.zero_add]
    have := turnsL_cons_le e L2
    omega
  | x :: y :: l, L2 => by
    have ih := turnsL_append_cons e (y :: l) L2
    simp only [List.cons_append, turnsL] at ih ⊢
    omega

theorem turnsL_map {g : α → β} : ∀ {L : List α},
    (∀ x ∈ L, ∀ y ∈ L, g x = g y → x = y) → turnsL (L.map g) = turnsL L
  | [], _ => rfl
  | [_], _ => rfl
  | x :: y :: l, hg => by
    have ih := turnsL_map (L := y :: l) (fun a ha b hb =>
      hg a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))
    simp only [List.map_cons] at ih
    simp only [List.map_cons, turnsL]
    rw [ih]
    congr 1
    by_cases h : x = y
    · subst h; simp
    · have h' : g x ≠ g y := fun e => h (hg x (by simp) y (by simp) e)
      simp [h, h']

theorem turnsL_snoc (e : α) : ∀ (L : List α),
    turnsL (L ++ [e]) = turnsL L + match L.getLast? with | none => 0 | some x => if x = e then 0 else 1
  | [] => by simp [turnsL]
  | [x] => by simp [turnsL]
  | x :: y :: l => by
    have ih := turnsL_snoc e (y :: l)
    simp only [List.cons_append, turnsL, List.getLast?_cons_cons] at ih ⊢
    omega

theorem turnsL_reverse : ∀ (L : List α), turnsL L.reverse = turnsL L
  | [] => rfl
  | [x] => rfl
  | x :: y :: l => by
    have ih := turnsL_reverse (y :: l)
    rw [List.reverse_cons, turnsL_snoc, ih]
    have hlast : (y :: l).reverse.getLast? = some y := by simp
    rw [hlast]
    simp only [turnsL]
    by_cases h : x = y
    · subst h; simp
    · have h' : y ≠ x := Ne.symm h
      simp [h, h']; omega

end Turns

theorem turnsL_dirs_append {P Q : List Cell} {u v : Cell} (hP : P.getLast? = some u)
    (hQ : Q.head? = some v) : turnsL (dirs P) + turnsL (dirs Q) ≤ turnsL (dirs (P ++ Q)) := by
  rw [dirs_append hP hQ]
  exact turnsL_append_cons (dvec u v) (dirs P) (dirs Q)

theorem turnsL_dirs_map {f : Cell → Cell} {g : ℤ × ℤ → ℤ × ℤ} {P : List Cell}
    (hfg : ∀ p ∈ P, ∀ q ∈ P, dvec (f p) (f q) = g (dvec p q)) (hg : Function.Injective g) :
    turnsL (dirs (P.map f)) = turnsL (dirs P) := by
  rw [dirs_map hfg]
  exact turnsL_map (fun x _ y _ h => hg h)

theorem turnsL_dirs_reverse (P : List Cell) : turnsL (dirs P.reverse) = turnsL (dirs P) := by
  rw [dirs_reverse, turnsL_reverse]
  exact turnsL_map (fun x _ y _ h => by
    unfold dneg at h; simp only [Prod.mk.injEq, neg_inj] at h; exact Prod.ext h.1 h.2)

/-! ## The run invariant -/

def RunInv (P : List Cell) : Prop :=
  RunLE 11 (dirs P) ∧ PreLE 5 (dirs P) ∧ SufLE 5 (dirs P) ∧ NotConst (dirs P)

theorem RunInv.append {P Q : List Cell} {u v : Cell} (hP : RunInv P) (hQ : RunInv Q)
    (hu : P.getLast? = some u) (hv : Q.head? = some v) : RunInv (P ++ Q) := by
  obtain ⟨r1, p1, s1, n1⟩ := hP
  obtain ⟨r2, p2, s2, n2⟩ := hQ
  unfold RunInv
  rw [dirs_append hu hv]
  exact ⟨run_append r1 (run_cons r2 p2 (by norm_num) _) s1 (pre_cons p2 _) (by norm_num),
    pre_append p1 n1, suf_append (suf_cons s2 n2 _) (notConst_cons n2 _),
    notConst_append_left n1⟩

theorem RunInv.mapDirs {f : Cell → Cell} {g : ℤ × ℤ → ℤ × ℤ} {P : List Cell} (hP : RunInv P)
    (hfg : ∀ p ∈ P, ∀ q ∈ P, dvec (f p) (f q) = g (dvec p q)) (hg : Function.Injective g) :
    RunInv (P.map f) := by
  obtain ⟨r1, p1, s1, n1⟩ := hP
  have hi : ∀ x ∈ dirs P, ∀ y ∈ dirs P, g x = g y → x = y := fun x _ y _ h => hg h
  unfold RunInv
  rw [dirs_map hfg]
  exact ⟨run_map hi r1, pre_map hi p1, suf_map hi s1, notConst_map hi n1⟩

theorem dneg_injective : Function.Injective dneg := by
  intro x y h; unfold dneg at h; simp only [Prod.mk.injEq, neg_inj] at h; exact Prod.ext h.1 h.2

theorem RunInv.reverse {P : List Cell} (hP : RunInv P) : RunInv P.reverse := by
  obtain ⟨r1, p1, s1, n1⟩ := hP
  have hi : ∀ x ∈ dirs P, ∀ y ∈ dirs P, dneg x = dneg y → x = y :=
    fun x _ y _ h => dneg_injective h
  unfold RunInv
  rw [dirs_reverse]
  exact ⟨run_reverse (run_map hi r1), pre_reverse (suf_map hi s1), suf_reverse (pre_map hi p1),
    notConst_reverse (notConst_map hi n1)⟩

theorem RunInv.translate {P : List Cell} (hP : RunInv P) (o : Cell) :
    RunInv (P.map (tr o)) :=
  hP.mapDirs (g := id) (fun p _ q _ => by unfold dvec tr; ext <;> simp) Function.injective_id

theorem RunInv.transpose {P : List Cell} (hP : RunInv P) : RunInv (P.map Prod.swap) :=
  hP.mapDirs (g := Prod.swap) (fun _ _ _ _ => rfl) Prod.swap_injective

theorem RunInv.mirror {B : Box} {P : List Cell} (hP : RunInv P) (hB : ∀ p ∈ P, B.mem p) :
    RunInv (P.map B.refl) := by
  refine hP.mapDirs (g := fun d => (-d.1, d.2)) (fun p hp q hq => ?_) ?_
  · have h1 := hB p hp; have h2 := hB q hq
    unfold Box.mem at h1 h2
    unfold dvec Box.refl
    ext
    · simp; omega
    · simp
  · intro x y h; simp only [Prod.mk.injEq, neg_inj] at h; exact Prod.ext h.1 h.2

theorem RunInv.mirrorY {B : Box} {P : List Cell} (hP : RunInv P) (hB : ∀ p ∈ P, B.mem p) :
    RunInv (P.map B.reflY) := by
  refine hP.mapDirs (g := fun d => (d.1, -d.2)) (fun p hp q hq => ?_) ?_
  · have h1 := hB p hp; have h2 := hB q hq
    unfold Box.mem at h1 h2
    unfold dvec Box.reflY
    ext
    · simp
    · simp; omega
  · intro x y h; simp only [Prod.mk.injEq, neg_inj] at h; exact Prod.ext h.1 h.2

/-! ## Leaf pieces -/

/-- The base-4 digits of a move word, lowest first. -/
def digits : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n + 1, m => m % 4 :: digits n (m / 4)

/-- The move of digit `d`. -/
def dv4 (d : ℕ) : ℤ × ℤ :=
  if d = 0 then (1, 0) else if d = 1 then (-1, 0) else if d = 2 then (0, 1) else (0, -1)

theorem digits_lt : ∀ {n m x : ℕ}, x ∈ digits n m → x < 4
  | 0, _, _, h => by simp [digits] at h
  | n + 1, m, x, h => by
    simp only [digits, List.mem_cons] at h
    rcases h with rfl | h
    · exact Nat.mod_lt _ (by norm_num)
    · exact digits_lt h

theorem dv4_inj {x y : ℕ} (hx : x < 4) (hy : y < 4) (h : dv4 x = dv4 y) : x = y := by
  interval_cases x <;> interval_cases y <;> simp_all [dv4]

theorem dvec_mv {p : Cell} {d : ℕ} (hd : d < 4) (hadj : Adj p (mv p d)) : dvec p (mv p d) = dv4 d := by
  unfold Adj at hadj
  interval_cases d <;> simp [mv, dv4, dvec] at hadj ⊢ <;> omega

theorem decode_cons (n : ℕ) (p : Cell) (m : ℕ) : ∃ t, decode n p m = p :: t := by
  cases n <;> exact ⟨_, rfl⟩

theorem dirs_decode : ∀ {n : ℕ} {p : Cell} {m : ℕ}, (decode n p m).IsChain Adj →
    dirs (decode n p m) = (digits n m).map dv4
  | 0, _, _, _ => rfl
  | n + 1, p, m, hc => by
    obtain ⟨t, ht⟩ := decode_cons n (mv p (m % 4)) (m / 4)
    have hc' : (p :: decode n (mv p (m % 4)) (m / 4)).IsChain Adj := hc
    rw [ht] at hc'
    have hadj : Adj p (mv p (m % 4)) := (List.isChain_cons_cons.1 hc').1
    have hrest : (decode n (mv p (m % 4)) (m / 4)).IsChain Adj := by
      rw [ht]; exact (List.isChain_cons_cons.1 hc').2
    show dirs (p :: decode n (mv p (m % 4)) (m / 4)) = dv4 (m % 4) :: (digits n (m / 4)).map dv4
    rw [ht, dirs_cons_cons, ← ht, dirs_decode hrest, dvec_mv (Nat.mod_lt _ (by norm_num)) hadj]

/-! ### Boolean checks of a digit word -/

/-- The first block of `L` has at most `k` entries. -/
def preOK (k : ℕ) (L : List ℕ) : Bool :=
  !(decide (k + 1 ≤ L.length) && (L.take (k + 1)).all (· == L.headD 0))

theorem preOK_sound {k : ℕ} {L : List ℕ} (h : preOK k L = true) : PreLE k L := by
  intro n a hp
  by_contra hn
  have hrep : List.replicate (k + 1) a <+: List.replicate n a :=
    ⟨List.replicate (n - (k + 1)) a, by rw [← List.replicate_add]; congr 1; omega⟩
  have hp' := hrep.trans hp
  have hlen := hp'.length_le
  rw [List.length_replicate] at hlen
  have htake : L.take (k + 1) = List.replicate (k + 1) a := by
    have := List.prefix_iff_eq_take.1 hp'
    rw [List.length_replicate] at this
    exact this.symm
  have hhead : L.headD 0 = a := by
    obtain ⟨t, ht⟩ := hp'
    rw [← ht, List.replicate_succ]; rfl
  simp only [preOK, htake, hhead, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_false_iff_not, List.all_eq_false, List.mem_replicate, beq_iff_eq] at h
  rcases h with h | ⟨x, ⟨-, rfl⟩, hx⟩
  · exact h hlen
  · exact hx rfl

/-- Every block of `L` has at most `k` entries. -/
def runOK (k : ℕ) : List ℕ → Bool
  | [] => true
  | x :: l => preOK k (x :: l) && runOK k l

theorem runOK_sound {k : ℕ} : ∀ {L : List ℕ}, runOK k L = true → RunLE k L
  | [], _ => by
    intro n a hi
    have := hi.length_le
    simp at this
    omega
  | x :: l, h => by
    simp only [runOK, Bool.and_eq_true] at h
    intro n a hi
    rcases List.infix_cons_iff.1 hi with hp | hi'
    · exact preOK_sound h.1 n a hp
    · exact runOK_sound h.2 n a hi'

/-- The last block of `L` has at most `k` entries. -/
def sufOK (k : ℕ) (L : List ℕ) : Bool := preOK k L.reverse

theorem sufOK_sound {k : ℕ} {L : List ℕ} (h : sufOK k L = true) : SufLE k L := by
  intro n a hs
  apply preOK_sound h n a
  rw [← List.reverse_replicate]
  exact List.reverse_prefix.2 hs

/-- `L` has two different entries. -/
def ncOK (L : List ℕ) : Bool := L.any (fun x => x != L.headD 0)

theorem ncOK_sound {L : List ℕ} (h : ncOK L = true) : NotConst L := by
  simp only [ncOK, List.any_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨x, hx, hne⟩ := h
  cases L with
  | nil => simp at hx
  | cons y l => exact ⟨x, hx, y, by simp, hne⟩

theorem digits_length : ∀ (n m : ℕ), (digits n m).length = n
  | 0, _ => rfl
  | n + 1, m => by simp [digits, digits_length n (m / 4)]

theorem turnsL_dirs_decode {n : ℕ} {p : Cell} {m : ℕ} (hc : (decode n p m).IsChain Adj) :
    turnsL (dirs (decode n p m)) = turnsL (digits n m) := by
  rw [dirs_decode hc]
  exact turnsL_map (fun x hx y hy h => dv4_inj (digits_lt hx) (digits_lt hy) h)

/-- The run and turn-density checks of one stored piece. -/
def pieceOK (L : List ℕ) : Bool :=
  runOK 5 L && preOK 5 L && sufOK 5 L && ncOK L && decide (2 * (L.length + 1) ≤ 5 * turnsL L)

theorem RunInv_decode {n : ℕ} {p : Cell} {m : ℕ} (hc : (decode n p m).IsChain Adj)
    (hok : pieceOK (digits n m) = true) : RunInv (decode n p m) := by
  simp only [pieceOK, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, -⟩ := hok
  have hi : ∀ x ∈ digits n m, ∀ y ∈ digits n m, dv4 x = dv4 y → x = y :=
    fun x hx y hy h => dv4_inj (digits_lt hx) (digits_lt hy) h
  unfold RunInv
  rw [dirs_decode hc]
  exact ⟨(run_map hi (runOK_sound h1)).mono (by norm_num), pre_map hi (preOK_sound h2),
    suf_map hi (sufOK_sound h3), notConst_map hi (ncOK_sound h4)⟩

theorem Turns25_decode {n : ℕ} {p : Cell} {m : ℕ} (hc : (decode n p m).IsChain Adj)
    (hok : pieceOK (digits n m) = true) :
    2 * (decode n p m).length ≤ 5 * turnsL (dirs (decode n p m)) := by
  simp only [pieceOK, Bool.and_eq_true, decide_eq_true_eq] at hok
  rw [decode_length, turnsL_dirs_decode hc]
  simpa [digits_length] using hok.2


/-! ### Leaf tables -/

/-- Every stored one-path leaf path of the `w × h` box passes the run checks. -/
def leaf1RunShape (w h : ℕ) : Bool :=
  corners.all fun ka => corners.all fun kb => (ka == kb) ||
    (nearCells w h ka).all fun a => (nearCells w h kb).all fun b =>
      !(decide (Compat ⟨0, 0, w, h⟩ a b)) || pieceOK (digits (w * h - 1) (look1 w h a b))

theorem leaf1run_4_4 : leaf1RunShape 4 4 = true := by decide +kernel
theorem leaf1run_5_4 : leaf1RunShape 5 4 = true := by decide +kernel
theorem leaf1run_5_5 : leaf1RunShape 5 5 = true := by decide +kernel
theorem leaf1run_6_4 : leaf1RunShape 6 4 = true := by decide +kernel
theorem leaf1run_6_5 : leaf1RunShape 6 5 = true := by decide +kernel
theorem leaf1run_6_6 : leaf1RunShape 6 6 = true := by decide +kernel
theorem leaf1run_7_4 : leaf1RunShape 7 4 = true := by decide +kernel
theorem leaf1run_7_5 : leaf1RunShape 7 5 = true := by decide +kernel
theorem leaf1run_7_6 : leaf1RunShape 7 6 = true := by decide +kernel
theorem leaf1run_7_7 : leaf1RunShape 7 7 = true := by decide +kernel
theorem leaf1run_8_4 : leaf1RunShape 8 4 = true := by decide +kernel
theorem leaf1run_8_5 : leaf1RunShape 8 5 = true := by decide +kernel
theorem leaf1run_8_6 : leaf1RunShape 8 6 = true := by decide +kernel
theorem leaf1run_8_7 : leaf1RunShape 8 7 = true := by decide +kernel
theorem leaf1run_8_8 : leaf1RunShape 8 8 = true := by decide +kernel
theorem leaf1run_9_4 : leaf1RunShape 9 4 = true := by decide +kernel
theorem leaf1run_9_5 : leaf1RunShape 9 5 = true := by decide +kernel
theorem leaf1run_9_6 : leaf1RunShape 9 6 = true := by decide +kernel
theorem leaf1run_9_7 : leaf1RunShape 9 7 = true := by decide +kernel
theorem leaf1run_9_8 : leaf1RunShape 9 8 = true := by decide +kernel
theorem leaf1run_9_9 : leaf1RunShape 9 9 = true := by decide +kernel
theorem leaf1run_10_4 : leaf1RunShape 10 4 = true := by decide +kernel
theorem leaf1run_10_5 : leaf1RunShape 10 5 = true := by decide +kernel
theorem leaf1run_10_6 : leaf1RunShape 10 6 = true := by decide +kernel
theorem leaf1run_10_7 : leaf1RunShape 10 7 = true := by decide +kernel
theorem leaf1run_10_8 : leaf1RunShape 10 8 = true := by decide +kernel
theorem leaf1run_10_9 : leaf1RunShape 10 9 = true := by decide +kernel
theorem leaf1run_10_10 : leaf1RunShape 10 10 = true := by decide +kernel
theorem leaf1run_11_4 : leaf1RunShape 11 4 = true := by decide +kernel
theorem leaf1run_11_5 : leaf1RunShape 11 5 = true := by decide +kernel
theorem leaf1run_11_6 : leaf1RunShape 11 6 = true := by decide +kernel
theorem leaf1run_11_7 : leaf1RunShape 11 7 = true := by decide +kernel
theorem leaf1run_11_8 : leaf1RunShape 11 8 = true := by decide +kernel
theorem leaf1run_11_9 : leaf1RunShape 11 9 = true := by decide +kernel
theorem leaf1run_11_10 : leaf1RunShape 11 10 = true := by decide +kernel
theorem leaf1run_11_11 : leaf1RunShape 11 11 = true := by decide +kernel

theorem leaf1RunShape_ok {w h : ℕ} (h4 : 4 ≤ h) (hhw : h ≤ w) (hw : w ≤ 11) :
    leaf1RunShape w h = true := by
  interval_cases w <;> interval_cases h
  exacts [leaf1run_4_4, leaf1run_5_4, leaf1run_5_5, leaf1run_6_4, leaf1run_6_5, leaf1run_6_6, leaf1run_7_4, leaf1run_7_5, leaf1run_7_6, leaf1run_7_7, leaf1run_8_4, leaf1run_8_5, leaf1run_8_6, leaf1run_8_7, leaf1run_8_8, leaf1run_9_4, leaf1run_9_5, leaf1run_9_6, leaf1run_9_7, leaf1run_9_8, leaf1run_9_9, leaf1run_10_4, leaf1run_10_5, leaf1run_10_6, leaf1run_10_7, leaf1run_10_8, leaf1run_10_9, leaf1run_10_10, leaf1run_11_4, leaf1run_11_5, leaf1run_11_6, leaf1run_11_7, leaf1run_11_8, leaf1run_11_9, leaf1run_11_10, leaf1run_11_11]

theorem leaf1_runs {w h : ℕ} {a b : Cell} (hinv : Inv1 ⟨0, 0, w, h⟩ a b) (hhw : h ≤ w)
    (hw : w ≤ 11) : RunInv (leafPath1 w h a b) := by
  have hcov := leaf1_cover hinv hhw hw
  obtain ⟨⟨_, hh4, _, _⟩, hc, ka, kb, hne, ha, hb⟩ := hinv
  have hall := leaf1RunShape_ok hh4 hhw hw
  simp only [leaf1RunShape, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, beq_iff_eq] at hall
  rcases hall ka (mem_corners ka) kb (mem_corners kb) with heq | hok
  · exact absurd heq hne
  rcases hok a (mem_nearCells ha) b (mem_nearCells hb) with hbad | hok
  · exact absurd hc hbad
  exact RunInv_decode hcov.path.2.2 hok

theorem leaf1_turns {w h : ℕ} {a b : Cell} (hinv : Inv1 ⟨0, 0, w, h⟩ a b) (hhw : h ≤ w)
    (hw : w ≤ 11) : 2 * (leafPath1 w h a b).length ≤ 5 * turnsL (dirs (leafPath1 w h a b)) := by
  have hcov := leaf1_cover hinv hhw hw
  obtain ⟨⟨_, hh4, _, _⟩, hc, ka, kb, hne, ha, hb⟩ := hinv
  have hall := leaf1RunShape_ok hh4 hhw hw
  simp only [leaf1RunShape, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, beq_iff_eq] at hall
  rcases hall ka (mem_corners ka) kb (mem_corners kb) with heq | hok
  · exact absurd heq hne
  rcases hok a (mem_nearCells ha) b (mem_nearCells hb) with hbad | hok
  · exact absurd hc hbad
  exact Turns25_decode hcov.path.2.2 hok

/-- Both stored strip paths of the `cs × M` strip pass the run checks. -/
def leaf2RunShape (cs M : ℕ) : Bool :=
  (nearCells cs M (false, false)).all fun A => (nearCells cs M (false, true)).all fun Bc =>
    !(decide (StripCol M A Bc)) ||
    (pieceOK (digits (look2 cs M A Bc).1 (look2 cs M A Bc).2.1) &&
     pieceOK (digits (cs * M - (look2 cs M A Bc).1 - 2) (look2 cs M A Bc).2.2))

theorem leaf2run_4_4 : leaf2RunShape 4 4 = true := by decide +kernel
theorem leaf2run_4_5 : leaf2RunShape 4 5 = true := by decide +kernel
theorem leaf2run_4_6 : leaf2RunShape 4 6 = true := by decide +kernel
theorem leaf2run_4_7 : leaf2RunShape 4 7 = true := by decide +kernel
theorem leaf2run_4_8 : leaf2RunShape 4 8 = true := by decide +kernel
theorem leaf2run_4_9 : leaf2RunShape 4 9 = true := by decide +kernel
theorem leaf2run_4_10 : leaf2RunShape 4 10 = true := by decide +kernel
theorem leaf2run_4_11 : leaf2RunShape 4 11 = true := by decide +kernel
theorem leaf2run_6_4 : leaf2RunShape 6 4 = true := by decide +kernel
theorem leaf2run_6_5 : leaf2RunShape 6 5 = true := by decide +kernel
theorem leaf2run_6_6 : leaf2RunShape 6 6 = true := by decide +kernel
theorem leaf2run_6_7 : leaf2RunShape 6 7 = true := by decide +kernel
theorem leaf2run_6_8 : leaf2RunShape 6 8 = true := by decide +kernel
theorem leaf2run_6_9 : leaf2RunShape 6 9 = true := by decide +kernel
theorem leaf2run_6_10 : leaf2RunShape 6 10 = true := by decide +kernel
theorem leaf2run_6_11 : leaf2RunShape 6 11 = true := by decide +kernel
theorem leaf2run_8_4 : leaf2RunShape 8 4 = true := by decide +kernel
theorem leaf2run_8_5 : leaf2RunShape 8 5 = true := by decide +kernel
theorem leaf2run_8_6 : leaf2RunShape 8 6 = true := by decide +kernel
theorem leaf2run_8_7 : leaf2RunShape 8 7 = true := by decide +kernel
theorem leaf2run_8_8 : leaf2RunShape 8 8 = true := by decide +kernel
theorem leaf2run_8_9 : leaf2RunShape 8 9 = true := by decide +kernel
theorem leaf2run_8_10 : leaf2RunShape 8 10 = true := by decide +kernel
theorem leaf2run_8_11 : leaf2RunShape 8 11 = true := by decide +kernel
theorem leaf2run_10_4 : leaf2RunShape 10 4 = true := by decide +kernel
theorem leaf2run_10_5 : leaf2RunShape 10 5 = true := by decide +kernel
theorem leaf2run_10_6 : leaf2RunShape 10 6 = true := by decide +kernel
theorem leaf2run_10_7 : leaf2RunShape 10 7 = true := by decide +kernel
theorem leaf2run_10_8 : leaf2RunShape 10 8 = true := by decide +kernel
theorem leaf2run_10_9 : leaf2RunShape 10 9 = true := by decide +kernel
theorem leaf2run_10_10 : leaf2RunShape 10 10 = true := by decide +kernel
theorem leaf2run_10_11 : leaf2RunShape 10 11 = true := by decide +kernel

theorem leaf2RunShape_ok {cs M : ℕ} (he : cs % 2 = 0) (h4 : 4 ≤ cs) (h10 : cs ≤ 10)
    (hM4 : 4 ≤ M) (hM : M ≤ 11) : leaf2RunShape cs M = true := by
  interval_cases cs <;> interval_cases M <;> (try omega)
  exacts [leaf2run_4_4, leaf2run_4_5, leaf2run_4_6, leaf2run_4_7, leaf2run_4_8, leaf2run_4_9, leaf2run_4_10, leaf2run_4_11, leaf2run_6_4, leaf2run_6_5, leaf2run_6_6, leaf2run_6_7, leaf2run_6_8, leaf2run_6_9, leaf2run_6_10, leaf2run_6_11, leaf2run_8_4, leaf2run_8_5, leaf2run_8_6, leaf2run_8_7, leaf2run_8_8, leaf2run_8_9, leaf2run_8_10, leaf2run_8_11, leaf2run_10_4, leaf2run_10_5, leaf2run_10_6, leaf2run_10_7, leaf2run_10_8, leaf2run_10_9, leaf2run_10_10, leaf2run_10_11]

theorem leaf2_runs {cs M : ℕ} {A Bc : Cell} (he : cs % 2 = 0) (h4 : 4 ≤ cs) (h10 : cs ≤ 10)
    (hM4 : 4 ≤ M) (hM : M ≤ 11) (hA : NearC ⟨0, 0, cs, M⟩ (false, false) A)
    (hB : NearC ⟨0, 0, cs, M⟩ (false, true) Bc) (hc : StripCol M A Bc) :
    ∀ P ∈ stripPaths0 cs M A Bc, RunInv P := by
  have hcov := (leaf2_cover he h4 h10 hM4 hM hA hB hc).1
  unfold stripPaths0 at hcov
  obtain ⟨hp1, hrest⟩ := List.forall₂_cons.1 hcov
  obtain ⟨hp2, -⟩ := List.forall₂_cons.1 hrest
  have hall := leaf2RunShape_ok he h4 h10 hM4 hM
  simp only [leaf2RunShape, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, Bool.and_eq_true] at hall
  rcases hall A (mem_nearCells hA) Bc (mem_nearCells hB) with hbad | ⟨hok1, hok2⟩
  · exact absurd hc hbad
  intro P hP
  simp only [stripPaths0, List.mem_cons, List.not_mem_nil, or_false] at hP
  rcases hP with rfl | rfl
  · exact RunInv_decode hp1.2.2 hok1
  · exact RunInv_decode hp2.2.2 hok2

theorem leaf2_turns {cs M : ℕ} {A Bc : Cell} (he : cs % 2 = 0) (h4 : 4 ≤ cs) (h10 : cs ≤ 10)
    (hM4 : 4 ≤ M) (hM : M ≤ 11) (hA : NearC ⟨0, 0, cs, M⟩ (false, false) A)
    (hB : NearC ⟨0, 0, cs, M⟩ (false, true) Bc) (hc : StripCol M A Bc) :
    ∀ P ∈ stripPaths0 cs M A Bc, 2 * P.length ≤ 5 * turnsL (dirs P) := by
  have hcov := (leaf2_cover he h4 h10 hM4 hM hA hB hc).1
  unfold stripPaths0 at hcov
  obtain ⟨hp1, hrest⟩ := List.forall₂_cons.1 hcov
  obtain ⟨hp2, -⟩ := List.forall₂_cons.1 hrest
  have hall := leaf2RunShape_ok he h4 h10 hM4 hM
  simp only [leaf2RunShape, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, Bool.and_eq_true] at hall
  rcases hall A (mem_nearCells hA) Bc (mem_nearCells hB) with hbad | ⟨hok1, hok2⟩
  · exact absurd hc hbad
  intro P hP
  simp only [stripPaths0, List.mem_cons, List.not_mem_nil, or_false] at hP
  rcases hP with rfl | rfl
  · exact Turns25_decode hp1.2.2 hok1
  · exact Turns25_decode hp2.2.2 hok2

/-! ## Runs of the construction -/

/-- `go` gives paths with the run invariant on every corner job of a box
smaller than `B`. -/
def RecRun (go : Box → Cell → Cell → List Cell) (B : Box) : Prop :=
  ∀ B' a' b', Inv1 B' a' b' → B'.w + B'.h < B.w + B.h → RunInv (go B' a' b')

theorem RunInv.append3 {P Q R : List Cell} {u v x y : Cell} (hP : RunInv P) (hQ : RunInv Q)
    (hR : RunInv R) (hu : P.getLast? = some u) (hv : Q.head? = some v)
    (hx : Q.getLast? = some x) (hy : R.head? = some y) : RunInv (P ++ Q ++ R) := by
  have hQne : Q ≠ [] := by rintro rfl; simp at hv
  refine RunInv.append (u := x) (hP.append hQ hu hv) hR ?_ hy
  rw [List.getLast?_append_of_ne_nil _ hQne]; exact hx

theorem case1_runs {go : Box → Cell → Cell → List Cell} {B : Box} {a b : Cell} {ay by' : Bool}
    (hrec : RecOK go B) (hrun : RecRun go B) (hs : ShapeOK B) (hhw : B.h ≤ B.w)
    (h12 : 12 ≤ B.w) (hc : Compat B a b) (ha : NearC B (false, ay) a)
    (hb : NearC B (true, by') b) : RunInv (case1 go B a b) := by
  obtain ⟨x0, y0, w, h⟩ := B
  dsimp only at hhw h12
  unfold case1 j1v j1u
  dsimp only
  have hcs := (cut1_spec w h).1
  have hlo := c1_lo hs hhw h12 (cut1_spec w h) (flipK_spec (x0 + cut1 w h - 1, y0) a) ha
  have hhi := c1_hi hs hhw h12 (cut1_spec w h) (flipK_spec (x0 + cut1 w h - 1, y0) a) hc hb
  exact RunInv.append (hrun _ _ _ hlo (by dsimp only [Box.lox, Box.hix, Box.loy, Box.hiy]; omega)) (hrun _ _ _ hhi (by dsimp only [Box.lox, Box.hix, Box.loy, Box.hiy]; omega))
    (hrec _ _ _ hlo (by dsimp only [Box.lox, Box.hix, Box.loy, Box.hiy]; omega)).path.2.1 (hrec _ _ _ hhi (by dsimp only [Box.lox, Box.hix, Box.loy, Box.hiy]; omega)).path.1

theorem case2a_runs {go : Box → Cell → Cell → List Cell} {B : Box} {a b : Cell}
    (hrec : RecOK go B) (hrun : RecRun go B) (hs : ShapeOK B) (hhw : B.h ≤ B.w)
    (h12 : 12 ≤ B.w) (hok : Ok2a B.w B.h) (hc : Compat B a b) (ha : NearC B (false, false) a)
    (hb : NearC B (false, true) b) : RunInv (case2a go B a b) := by
  obtain ⟨x0, y0, w, h⟩ := B
  dsimp only at hhw h12 hok
  have hok' := hok
  unfold Ok2a at hok'
  unfold case2a j2v j2u
  dsimp only
  have hr := (r2a_spec w h).1
  have hlo := c2a_lo hs hhw h12 (r2a_spec w h) hok
    (flipK_spec (x0 + w - 1, y0 + r2a w h - 1) a) ha
  have hhi := c2a_hi hs hhw h12 (r2a_spec w h) hok
    (flipK_spec (x0 + w - 1, y0 + r2a w h - 1) a) hc hb
  exact RunInv.append (hrun _ _ _ hlo (by dsimp only [Box.lox, Box.hix, Box.loy, Box.hiy]; omega)) (hrun _ _ _ hhi (by dsimp only [Box.lox, Box.hix, Box.loy, Box.hiy]; omega))
    (hrec _ _ _ hlo (by dsimp only [Box.lox, Box.hix, Box.loy, Box.hiy]; omega)).path.2.1 (hrec _ _ _ hhi (by dsimp only [Box.lox, Box.hix, Box.loy, Box.hiy]; omega)).path.1

theorem c2b_leaf_runs {x0 y0 w h cs : ℕ} {a b : Cell}
    (hs : ShapeOK ⟨x0, y0, w, h⟩) (h12 : 12 ≤ w)
    (hcs : cs % 2 = 0 ∧ cs ≤ w / 2 ∧ cs ≤ 3 * (h / 2) ∧
      (w / 2 ≤ cs + 1 ∨ 3 * (h / 2) ≤ cs + 1))
    (hl : cs ≤ 11 ∧ h ≤ 11) (hab : Compat ⟨x0, y0, w, h⟩ a b)
    (ha : NearC ⟨x0, y0, w, h⟩ (false, false) a) (hb : NearC ⟨x0, y0, w, h⟩ (false, true) b) :
    ∀ P ∈ (stripPaths0 cs h (toO ⟨x0, y0, w, h⟩ a) (toO ⟨x0, y0, w, h⟩ b)).map
        (List.map (tr (x0, y0))), RunInv P := by
  obtain ⟨s1, s2, s3, s4⟩ := hs
  obtain ⟨c1, c2, c3, c4⟩ := hcs
  obtain ⟨⟨ha1, ha2, ha3, ha4⟩, had⟩ := ha
  obtain ⟨⟨hb1, hb2, hb3, hb4⟩, hbd⟩ := hb
  obtain ⟨hp1, hp2⟩ := hab
  dsimp only at *
  simp only [Bool.cond_false, Bool.cond_true] at had hbd
  have hcs6 : 6 ≤ cs := by omega
  have sc : StripCol h (toO ⟨x0, y0, w, h⟩ a) (toO ⟨x0, y0, w, h⟩ b) := by
    clear * - hp1 hp2 ha1 ha3 hb1 hb3
    unfold StripCol toO col; dsimp only
    simp only [col] at hp1 hp2
    by_cases hodd : w % 2 = 1 ∧ h % 2 = 1
    · have := hp1 hodd; clear hp1 hp2; right; omega
    · have := hp2 hodd; clear hp1 hp2; left; omega
  clear hp1 hp2
  have nA : NearC ⟨0, 0, cs, h⟩ (false, false) (toO ⟨x0, y0, w, h⟩ a) := by
    clear * - ha1 ha3 had hcs6 s2
    unfold toO NearC Box.mem; dsimp only; simp only [Bool.cond_false]; omega
  have nB : NearC ⟨0, 0, cs, h⟩ (false, true) (toO ⟨x0, y0, w, h⟩ b) := by
    clear * - hb1 hb3 hb4 hbd hcs6 s2
    unfold toO NearC Box.mem; dsimp only; simp only [Bool.cond_false, Bool.cond_true]; omega
  intro P hP
  obtain ⟨Q, hQ, rfl⟩ := List.mem_map.1 hP
  exact (leaf2_runs c1 (by omega) (by omega) s2 hl.2 nA nB sc Q hQ).translate _

theorem case2b_runs {go : Box → Cell → Cell → List Cell} {B : Box} {a b : Cell}
    (hrec : RecOK go B) (hrun : RecRun go B) (hs : ShapeOK B) (hhw : B.h ≤ B.w)
    (h12 : 12 ≤ B.w) (hc : Compat B a b) (ha : NearC B (false, false) a)
    (hb : NearC B (false, true) b) : RunInv (case2b go B a b) := by
  obtain ⟨x0, y0, w, h⟩ := B
  dsimp only at hhw h12
  have hcs := cs2b_spec w h
  have s2 : 4 ≤ h := hs.2.1
  have hrest := c2b_rest hs hhw h12 hcs (flipK_spec (x0 + cs2b w h - 1, y0) a)
    (flipK_spec (x0 + cs2b w h - 1, y0 + h - 1) b) hc
  have hR := hrec _ _ _ hrest (by dsimp only [Box.lox, Box.hix, Box.loy, Box.hiy]; omega)
  have hRr := hrun _ _ _ hrest (by dsimp only [Box.lox, Box.hix, Box.loy, Box.hiy]; omega)
  unfold case2b
  dsimp only
  split_ifs with hl
  · have hL : Cover ((⟨x0, y0, w, h⟩ : Box).lox (cs2b w h))
        [(a, ujS1 ⟨x0, y0, w, h⟩ a), (ujS2 ⟨x0, y0, w, h⟩ b, b)]
        [sPath ⟨x0, y0, w, h⟩ a b 0, sPath ⟨x0, y0, w, h⟩ a b 1] :=
      c2b_leaf hs h12 hcs hl hc ha hb
    have hLr := c2b_leaf_runs hs h12 hcs hl hc ha hb
    have e : (stripPaths0 (cs2b w h) h (toO ⟨x0, y0, w, h⟩ a) (toO ⟨x0, y0, w, h⟩ b)).map
        (List.map (tr (x0, y0))) = [sPath ⟨x0, y0, w, h⟩ a b 0, sPath ⟨x0, y0, w, h⟩ a b 1] := rfl
    rw [e] at hLr
    obtain ⟨hP1, hrest2⟩ := List.forall₂_cons.1 hL.1
    obtain ⟨hP2, -⟩ := List.forall₂_cons.1 hrest2
    exact RunInv.append3 (hLr _ (by simp)) hRr (hLr _ (by simp)) hP1.2.1 hR.path.1 hR.path.2.1
      hP2.1
  · have hlo := c2b_lo hs hhw h12 hcs hl (flipK_spec (x0 + cs2b w h - 1, y0) a) ha
    have hhi := c2b_hi hs hhw h12 hcs hl (flipK_spec (x0 + cs2b w h - 1, y0 + h - 1) b) hb
    exact RunInv.append3 (hrun _ _ _ hlo (by dsimp only [Box.lox, Box.hix, Box.loy, Box.hiy]; omega)) hRr
      (hrun _ _ _ hhi (by dsimp only [Box.lox, Box.hix, Box.loy, Box.hiy]; omega)) (hrec _ _ _ hlo (by dsimp only [Box.lox, Box.hix, Box.loy, Box.hiy]; omega)).path.2.1
      hR.path.1 hR.path.2.1 (hrec _ _ _ hhi (by dsimp only [Box.lox, Box.hix, Box.loy, Box.hiy]; omega)).path.1

theorem case3_runs {go : Box → Cell → Cell → List Cell} {B : Box} {a b : Cell}
    (hrec : RecOK go B) (hrun : RecRun go B) (hw8 : 8 ≤ B.w) (hh8 : 8 ≤ B.h)
    (ha1 : 2 * B.w ≤ 3 * B.h) (ha2 : 2 * B.h ≤ 3 * B.w)
    (hc : Compat B a b) (ha : NearC B (false, false) a) (hb : NearC B (true, false) b) :
    RunInv (case3 go B a b) := by
  obtain ⟨x0, y0, w, h⟩ := B
  dsimp only at hw8 hh8 ha1 ha2
  have hr := r3h_spec h
  unfold case3 h3j1v h3j2v h3j1u h3j2u
  dsimp only [Box.loy, Box.hiy, Box.lox, Box.hix]
  have h1 := c3_b1 hw8 hh8 ha1 ha2 hr (flipK_spec _ a) ha
  have h2 := c3_b2 hw8 hh8 ha1 ha2 hr (flipK_spec _ a) (flipK_spec _ b) hc
  have h3 := c3_b3 hw8 hh8 ha1 ha2 hr (flipK_spec _ b) hb
  exact RunInv.append3
    (hrun _ _ _ h1 (by dsimp only; omega))
    (hrun _ _ _ h2 (by dsimp only; omega))
    (hrun _ _ _ h3 (by dsimp only; omega))
    (hrec _ _ _ h1 (by dsimp only; omega)).path.2.1
    (hrec _ _ _ h2 (by dsimp only; omega)).path.1
    (hrec _ _ _ h2 (by dsimp only; omega)).path.2.1
    (hrec _ _ _ h3 (by dsimp only; omega)).path.1

theorem stepB_runs {go : Box → Cell → Cell → List Cell} {B : Box} {a b : Cell} {ay by' : Bool}
    (hrec : RecOK go B) (hrun : RecRun go B) (hs : ShapeOK B) (hhw : B.h ≤ B.w)
    (h12 : 12 ≤ B.w) (hc : Compat B a b) (ha : NearC B (false, ay) a)
    (hb : NearC B (true, by') b) : RunInv (stepB go B a b) := by
  have s2 := hs.2.1
  have had := ha.2
  have hbd := hb.2
  have ham := ha.1
  have hbm := hb.1
  unfold Box.mem at ham hbm
  unfold stepB
  split_ifs with h3
  · cases ay <;> cases by' <;> simp only [Bool.cond_false, Bool.cond_true] at had hbd <;>
    first
    | exact case3_runs hrec hrun (by omega) (by omega) h3.2.2 (by omega) hc ha hb
    | omega
  · exact case1_runs hrec hrun hs hhw h12 hc ha hb

theorem stepF_runs {go : Box → Cell → Cell → List Cell} {B : Box} {a b : Cell}
    (hrec : RecOK go B) (hrun : RecRun go B) (hinv : Inv1 B a b) (hhw : B.h ≤ B.w)
    (h12 : 12 ≤ B.w) (hf : First B a b) : RunInv (stepF go B a b) := by
  obtain ⟨hs, hc, ⟨kax, kay⟩, ⟨kbx, kby⟩, hne, ha, hb⟩ := hinv
  have had := ha.2
  have hbd := hb.2
  have ham := ha.1
  have hbm := hb.1
  have s2 := hs.2.1
  unfold Box.mem at ham hbm
  unfold First at hf
  unfold stepF
  split_ifs with hb1 h3t hok htop
  · have hrecT : RecOK (fun B' a' b' => (go B'.T a'.swap b'.swap).map Prod.swap) B.T := by
      intro B' a' b' hi hlt
      have c := (hrec B'.T a'.swap b'.swap hi.transpose (by simp only [Box.T] at hlt ⊢; omega)).transpose
      simp only [List.map_cons, List.map_nil, Prod.swap_swap, Box.T_T] at c
      exact c
    have hrunT : RecRun (fun B' a' b' => (go B'.T a'.swap b'.swap).map Prod.swap) B.T := by
      intro B' a' b' hi hlt
      exact (hrun B'.T a'.swap b'.swap hi.transpose (by simp only [Box.T] at hlt ⊢; omega)).transpose
    have hinvT : Inv1 B.T a.swap b.swap := Inv1.transpose ⟨hs, hc, (kax, kay), (kbx, kby), hne, ha, hb⟩
    cases kax <;> cases kay <;> cases kbx <;> cases kby <;>
    simp only [Bool.cond_false, Bool.cond_true] at had hbd <;>
    first
    | exact absurd rfl hne
    | (have haT : NearC B.T (false, false) a.swap := by
         refine ⟨by unfold Box.mem Box.T; simp only [Prod.fst_swap, Prod.snd_swap]; omega, ?_⟩
         simp only [cond, Box.T, Prod.fst_swap, Prod.snd_swap]; omega
       have hbT : NearC B.T (true, false) b.swap := by
         refine ⟨by unfold Box.mem Box.T; simp only [Prod.fst_swap, Prod.snd_swap]; omega, ?_⟩
         simp only [cond, Box.T, Prod.fst_swap, Prod.snd_swap]; omega
       exact (case3_runs hrecT hrunT (by simp only [Box.T]; omega) (by simp only [Box.T]; omega)
         (by simp only [Box.T]; omega) (by simp only [Box.T]; omega) hinvT.2.1 haT hbT).transpose)
  · cases kax <;> cases kay <;> cases kbx <;> cases kby <;>
    simp only [Bool.cond_false, Bool.cond_true] at had hbd <;>
    first
    | exact absurd rfl hne
    | exact case2a_runs hrec hrun hs hhw h12 hok hc ha hb
    | omega
  · cases kax <;> cases kay <;> cases kbx <;> cases kby <;>
    simp only [Bool.cond_false, Bool.cond_true] at had hbd <;>
    first
    | exact absurd rfl hne
    | exact case2b_runs hrec hrun hs hhw h12 hc ha hb
    | omega
  · have hinvY : Inv1 B (B.reflY a) (B.reflY b) :=
      Inv1.mirrorY ⟨hs, hc, (kax, kay), (kbx, kby), hne, ha, hb⟩
    cases kax <;> cases kbx <;> simp only [Bool.cond_false, Bool.cond_true] at had hbd <;>
    first
    | (have haY : NearC B (false, !kay) (B.reflY a) := by
         refine ⟨by unfold Box.mem Box.reflY; simp only; omega, ?_⟩
         cases kay <;> simp only [cond, Box.reflY, Bool.not_false, Bool.not_true] at had ⊢ <;> omega
       have hbY : NearC B (true, !kby) (B.reflY b) := by
         refine ⟨by unfold Box.mem Box.reflY; simp only; omega, ?_⟩
         cases kby <;> simp only [cond, Box.reflY, Bool.not_false, Bool.not_true] at hbd ⊢ <;> omega
       have hcov := stepB_cover hrec hs hhw h12 hinvY.2.1 haY hbY
       exact (stepB_runs hrec hrun hs hhw h12 hinvY.2.1 haY hbY).mirrorY
         (fun p hp => (hcov.2.2 p).1 (by simpa using hp)))
  · cases kax <;> cases kbx <;> simp only [Bool.cond_false, Bool.cond_true] at had hbd <;>
    first
    | exact stepB_runs hrec hrun hs hhw h12 hc ha hb
    | omega

theorem stepS_runs {go : Box → Cell → Cell → List Cell} {B : Box} {a b : Cell}
    (hrec : RecOK go B) (hrun : RecRun go B) (hinv : Inv1 B a b) (hhw : B.h ≤ B.w)
    (h12 : 12 ≤ B.w) (hnr : ¬ (B.x0 + 1 < a.1 ∧ B.x0 + 1 < b.1)) :
    RunInv (stepS go B a b) := by
  unfold stepS
  split_ifs with hf
  · exact stepF_runs hrec hrun hinv hhw h12 hf
  · refine (stepF_runs hrec hrun hinv.symm hhw h12 ?_).reverse
    obtain ⟨hs, -, ⟨kax, kay⟩, ⟨kbx, kby⟩, hne, ⟨ham, had⟩, ⟨hbm, hbd⟩⟩ := hinv
    have s2 := hs.2.1
    unfold Box.mem at ham hbm
    unfold First at hf ⊢
    cases kax <;> cases kay <;> cases kbx <;> cases kby <;>
    simp only [Bool.cond_false, Bool.cond_true] at had hbd <;>
    first
    | exact absurd rfl hne
    | omega

theorem core_runs {go : Box → Cell → Cell → List Cell} {B : Box} {a b : Cell}
    (hrec : RecOK go B) (hrun : RecRun go B) (hinv : Inv1 B a b) (hhw : B.h ≤ B.w) :
    RunInv (core go B a b) := by
  unfold core
  split_ifs with hw hr
  · exact (leaf1_runs hinv.toOrigin hhw hw).translate _
  · obtain ⟨-, -, ⟨kax, kay⟩, -, -, ⟨ham, had⟩, ⟨hbm, -⟩⟩ := id hinv
    have hnr : ¬ (B.x0 + 1 < (B.refl a).1 ∧ B.x0 + 1 < (B.refl b).1) := by
      have ham' := ham
      unfold Box.mem at ham'
      unfold Box.refl; dsimp only
      cases kax <;> simp only [Bool.cond_false, Bool.cond_true] at had <;> omega
    have hcov := stepS_cover hrec hinv.mirror hhw (by omega) hnr
    refine (stepS_runs hrec hrun hinv.mirror hhw (by omega) hnr).mirror (fun p hp => ?_)
    exact (hcov.2.2 p).1 (by simpa using hp)
  · exact stepS_runs hrec hrun hinv hhw (by omega) hr

theorem solve_runs : ∀ (n : ℕ) (B : Box) (a b : Cell), Inv1 B a b → B.w + B.h ≤ n →
    RunInv (solve n B a b)
  | 0, _, _, _, hinv, hn => by obtain ⟨⟨s1, -, -, -⟩, -⟩ := hinv; omega
  | n + 1, B, a, b, hinv, hn => by
    unfold solve
    split_ifs with hhw
    · exact core_runs (fun B' a' b' hi hlt => solve_cover n B' a' b' hi (by omega))
        (fun B' a' b' hi hlt => solve_runs n B' a' b' hi (by omega)) hinv hhw
    · exact (core_runs (go := solve n) (B := B.T)
        (fun B' a' b' hi hlt => solve_cover n B' a' b' hi (by simp only [Box.T] at hlt; omega))
        (fun B' a' b' hi hlt => solve_runs n B' a' b' hi (by simp only [Box.T] at hlt; omega))
        hinv.transpose (by simp only [Box.T]; omega)).transpose

/-- Run bound of the corner construction: in `stPath B a b` every block of
equal consecutive moves has at most 11 moves, so every straight run has at
most 12 cells; the first and the last run have at most 6 cells. -/
theorem stPath_runs {B : Box} {a b : Cell} (h : Inv1 B a b) : RunInv (stPath B a b) :=
  solve_runs _ B a b h le_rfl

theorem stPath_run_le {B : Box} {a b : Cell} (h : Inv1 B a b) {n : ℕ} {d : ℤ × ℤ}
    (hrun : List.replicate n d <:+: dirs (stPath B a b)) : n ≤ 11 :=
  (stPath_runs h).1 n d hrun

end StGilbert
