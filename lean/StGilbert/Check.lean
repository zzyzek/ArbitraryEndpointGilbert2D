/-
SPDX-License-Identifier: CC0-1.0
Dedicated to the public domain under CC0 1.0 Universal.
-/
import StGilbert.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card

/-!
# Checking stored leaf paths

A stored path is a start cell and a move word: base-4 digits, first move in
the lowest digit, `0 = +x`, `1 = -x`, `2 = +y`, `3 = -y`. `decode n p m` is
the list of the `n + 1` cells visited.

`chk1` and `chk2` are Boolean checks, run by the kernel on the leaf tables.
`chk1_sound` and `chk2_sound` turn a passing check into a `Cover` of the box
`⟨0, 0, w, h⟩`. Repeated cells are detected with a bitmask of cell indices
`y * w + x`.
-/

namespace StGilbert

/-- One move from `p` in direction `d`. -/
def mv (p : Cell) (d : ℕ) : Cell :=
  if d = 0 then (p.1 + 1, p.2)
  else if d = 1 then (p.1 - 1, p.2)
  else if d = 2 then (p.1, p.2 + 1)
  else (p.1, p.2 - 1)

/-- The `n + 1` cells of the path that starts at `p` and follows the move
word `m`. -/
def decode : ℕ → Cell → ℕ → List Cell
  | 0, p, _ => [p]
  | n + 1, p, m => p :: decode n (mv p (m % 4)) (m / 4)

theorem decode_length (n : ℕ) (p : Cell) (m : ℕ) : (decode n p m).length = n + 1 := by
  induction n generalizing p m with
  | zero => rfl
  | succ n ih => simp [decode, ih]

theorem decode_head? (n : ℕ) (p : Cell) (m : ℕ) : (decode n p m).head? = some p := by
  cases n <;> rfl

/-- Boolean adjacency. -/
def adjB (p q : Cell) : Bool :=
  (p.2 == q.2 && (q.1 == p.1 + 1 || p.1 == q.1 + 1)) ||
  (p.1 == q.1 && (q.2 == p.2 + 1 || p.2 == q.2 + 1))

theorem adjB_sound {p q : Cell} (h : adjB p q = true) : Adj p q := by
  simp only [adjB, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  unfold Adj; omega

/-- Consecutive cells are adjacent. -/
def chainB : List Cell → Bool
  | p :: q :: l => adjB p q && chainB (q :: l)
  | _ => true

theorem chainB_sound : ∀ {L : List Cell}, chainB L = true → L.IsChain Adj
  | [], _ => .nil
  | [_], _ => .singleton _
  | p :: q :: l, h => by
    simp only [chainB, Bool.and_eq_true] at h
    exact .cons_cons (adjB_sound h.1) (chainB_sound h.2)

/-- Index of a cell in the bitmask of a box of width `w`. -/
def idx (w : ℕ) (p : Cell) : ℕ := p.2 * w + p.1

/-- Walk the cells, keeping a bitmask of visited indices. `none` if a cell
lies outside the `w × h` box at the origin or was visited before. -/
def walk (w h : ℕ) : ℕ → List Cell → Option ℕ
  | mask, [] => some mask
  | mask, p :: ps =>
    if p.1 < w ∧ p.2 < h ∧ mask.testBit (idx w p) = false then
      walk w h (mask ||| (1 <<< idx w p)) ps
    else none

theorem walk_sound {w h : ℕ} :
    ∀ {L : List Cell} {mask mask' : ℕ}, walk w h mask L = some mask' →
      L.Nodup ∧ (∀ p ∈ L, p.1 < w ∧ p.2 < h ∧ mask.testBit (idx w p) = false) ∧
      (∀ i, mask.testBit i = true → mask'.testBit i = true) ∧
      (∀ p ∈ L, mask'.testBit (idx w p) = true)
  | [], mask, mask', hw => by
    simp only [walk, Option.some.injEq] at hw
    subst hw
    simp
  | p :: ps, mask, mask', hw => by
    simp only [walk] at hw
    split_ifs at hw with hc
    obtain ⟨hnd, hin, hmono, hset⟩ := walk_sound hw
    have hbit : ∀ i, (mask ||| (1 <<< idx w p)).testBit i = (mask.testBit i || decide (idx w p = i)) := by
      intro i; rw [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine List.nodup_cons.2 ⟨?_, hnd⟩
      intro hp
      have := (hin p hp).2.2
      rw [hbit] at this
      simp at this
    · intro q hq
      rcases List.mem_cons.1 hq with rfl | hq
      · exact hc
      · have := (hin q hq).2.2
        rw [hbit] at this
        simp only [Bool.or_eq_false_iff] at this
        exact ⟨(hin q hq).1, (hin q hq).2.1, this.1⟩
    · intro i hi
      apply hmono
      rw [hbit, hi, Bool.true_or]
    · intro q hq
      rcases List.mem_cons.1 hq with rfl | hq
      · apply hmono; rw [hbit]; simp
      · exact hset q hq

/-- A duplicate-free list of `w * h` cells of the `w × h` box at the origin
contains every cell of the box. -/
theorem mem_of_card {w h : ℕ} {L : List Cell} (hnd : L.Nodup)
    (hin : ∀ p ∈ L, p.1 < w ∧ p.2 < h) (hlen : L.length = w * h) :
    ∀ p : Cell, p.1 < w → p.2 < h → p ∈ L := by
  classical
  have hsub : L.toFinset ⊆ Finset.range w ×ˢ Finset.range h := by
    intro p hp
    have := hin p (List.mem_toFinset.1 hp)
    simp [Finset.mem_product, this.1, this.2]
  have hcard : (Finset.range w ×ˢ Finset.range h).card ≤ L.toFinset.card := by
    rw [List.toFinset_card_of_nodup hnd, hlen, Finset.card_product, Finset.card_range,
      Finset.card_range]
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  intro p hx hy
  have : p ∈ Finset.range w ×ˢ Finset.range h := by simp [Finset.mem_product, hx, hy]
  rw [← heq] at this
  exact List.mem_toFinset.1 this

/-- The box of width `w` and height `h` at the origin. -/
def box0 (w h : ℕ) : Box := ⟨0, 0, w, h⟩

theorem box0_mem {w h : ℕ} {p : Cell} : (box0 w h).mem p ↔ p.1 < w ∧ p.2 < h := by
  simp [box0, Box.mem]

/-- One-path check: the path decoded from `a` and `m` ends at `b`, steps
between adjacent cells, and visits each cell of the box once. -/
def chk1 (w h : ℕ) (a b : Cell) (m : ℕ) : Bool :=
  decide (1 ≤ w * h) &&
  ((decode (w * h - 1) a m).getLast? == some b) &&
  chainB (decode (w * h - 1) a m) &&
  (walk w h 0 (decode (w * h - 1) a m)).isSome

theorem chk1_sound {w h : ℕ} {a b : Cell} {m : ℕ} (hc : chk1 w h a b m = true) :
    Cover (box0 w h) [(a, b)] [decode (w * h - 1) a m] := by
  simp only [chk1, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    Option.isSome_iff_exists] at hc
  obtain ⟨⟨⟨hpos, hlast⟩, hch⟩, mask', hw⟩ := hc
  obtain ⟨hnd, hin, -, -⟩ := walk_sound hw
  have hlen : (decode (w * h - 1) a m).length = w * h := by
    rw [decode_length]; omega
  refine ⟨?_, ?_, ?_⟩
  · exact List.Forall₂.cons ⟨decode_head? _ _ _, hlast, chainB_sound hch⟩ List.Forall₂.nil
  · simpa using hnd
  · intro p
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, box0_mem]
    constructor
    · intro hp; exact ⟨(hin p hp).1, (hin p hp).2.1⟩
    · intro hp; exact mem_of_card hnd (fun q hq => ⟨(hin q hq).1, (hin q hq).2.1⟩) hlen p hp.1 hp.2

/-- Two-path check: path one from `a1` (`n1` moves, word `m1`) ends at `b1`,
path two from `a2` (word `m2`, the remaining cells) ends at `b2`, and the
two together visit each cell of the box once. -/
def chk2 (w h : ℕ) (a1 b1 a2 b2 : Cell) (n1 m1 m2 : ℕ) : Bool :=
  decide (n1 + 2 ≤ w * h) &&
  ((decode n1 a1 m1).getLast? == some b1) &&
  ((decode (w * h - n1 - 2) a2 m2).getLast? == some b2) &&
  chainB (decode n1 a1 m1) &&
  chainB (decode (w * h - n1 - 2) a2 m2) &&
  ((walk w h 0 (decode n1 a1 m1)).bind (fun k => walk w h k (decode (w * h - n1 - 2) a2 m2))).isSome

theorem chk2_sound {w h : ℕ} {a1 b1 a2 b2 : Cell} {n1 m1 m2 : ℕ}
    (hc : chk2 w h a1 b1 a2 b2 n1 m1 m2 = true) :
    Cover (box0 w h) [(a1, b1), (a2, b2)]
      [decode n1 a1 m1, decode (w * h - n1 - 2) a2 m2] := by
  simp only [chk2, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    Option.isSome_iff_exists, Option.bind_eq_some_iff] at hc
  obtain ⟨⟨⟨⟨⟨hn, hl1⟩, hl2⟩, hc1⟩, hc2⟩, mask', k, hw1, hw2⟩ := hc
  set P := decode n1 a1 m1
  set Q := decode (w * h - n1 - 2) a2 m2
  obtain ⟨hnd1, hin1, -, hset1⟩ := walk_sound hw1
  obtain ⟨hnd2, hin2, -, -⟩ := walk_sound hw2
  have hdisj : ∀ p ∈ P, p ∉ Q := by
    intro p hp hq
    have h1 := hset1 p hp
    have h2 := (hin2 p hq).2.2
    rw [h1] at h2; exact Bool.noConfusion h2
  have hnd : (P ++ Q).Nodup := List.nodup_append.2 ⟨hnd1, hnd2, fun p hp q hq hpq => by
    subst hpq; exact hdisj p hp hq⟩
  have hin : ∀ p ∈ P ++ Q, p.1 < w ∧ p.2 < h := by
    intro p hp
    rcases List.mem_append.1 hp with hp | hp
    · exact ⟨(hin1 p hp).1, (hin1 p hp).2.1⟩
    · exact ⟨(hin2 p hp).1, (hin2 p hp).2.1⟩
  have hlen : (P ++ Q).length = w * h := by
    simp only [List.length_append, P, Q, decode_length]; omega
  refine ⟨?_, ?_, ?_⟩
  · exact List.Forall₂.cons ⟨decode_head? _ _ _, hl1, chainB_sound hc1⟩
      (List.Forall₂.cons ⟨decode_head? _ _ _, hl2, chainB_sound hc2⟩ List.Forall₂.nil)
  · simpa using hnd
  · intro p
    have hf : [P, Q].flatten = P ++ Q := by simp
    rw [hf, box0_mem]
    exact ⟨hin p, fun hp => mem_of_card hnd hin hlen p hp.1 hp.2⟩

end StGilbert
