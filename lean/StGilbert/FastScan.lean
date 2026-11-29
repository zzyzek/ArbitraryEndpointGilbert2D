/-
SPDX-License-Identifier: CC0-1.0
Dedicated to the public domain under CC0 1.0 Universal.
-/
import StGilbert.Runs

/-!
# Linear-time block check on digit lists

`runFast k L` checks in a single linear pass that every consecutive block of
equal entries in `L` has at most `k` entries (`runFast_sound`).
-/

namespace StGilbert

/-- Single-pass scanner tracking the previous value `prev` and current run
length `cnt`. -/
def runScan (k prev cnt : ℕ) : List ℕ → Bool
  | [] => true
  | x :: l =>
    if x = prev then decide (cnt + 1 ≤ k) && runScan k prev (cnt + 1) l
    else decide (1 ≤ k) && runScan k x 1 l

/-- Single-pass check that every block of equal entries of `L` has at most `k`
entries. -/
def runFast (k : ℕ) : List ℕ → Bool
  | [] => true
  | x :: l => decide (1 ≤ k) && runScan k x 1 l

theorem runScan_pre {k : ℕ} : ∀ (L : List ℕ) (prev cnt : ℕ),
    runScan k prev cnt L = true →
    ∀ n a, 1 ≤ n → List.replicate n a <+: L → (a = prev → cnt + n ≤ k) ∧ n ≤ k
  | [], _, _, _, n, _, hn, hp => by
    have := hp.length_le; simp at this; omega
  | x :: l, prev, cnt, h, n, a, hn, hp => by
    cases n with
    | zero => omega
    | succ m =>
      rw [List.replicate_succ] at hp
      obtain ⟨t, ht⟩ := hp
      simp only [List.cons_append, List.cons.injEq] at ht
      obtain ⟨rfl, ht'⟩ := ht
      by_cases hxp : a = prev
      · simp only [runScan, hxp, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h
        cases m with
        | zero => exact ⟨fun _ => by omega, by omega⟩
        | succ m' =>
          have ih := runScan_pre l prev (cnt + 1) h.2 (m' + 1) a (by omega) ⟨t, ht'⟩
          have := ih.1 hxp
          exact ⟨fun _ => by omega, by omega⟩
      · simp only [runScan, hxp, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h
        cases m with
        | zero => exact ⟨fun heq => absurd heq hxp, by omega⟩
        | succ m' =>
          have ih := runScan_pre l a 1 h.2 (m' + 1) a (by omega) ⟨t, ht'⟩
          have := ih.1 rfl
          exact ⟨fun heq => absurd heq hxp, by omega⟩

theorem runScan_sound {k : ℕ} : ∀ (L : List ℕ) (prev cnt : ℕ),
    runScan k prev cnt L = true → RunLE k L := by
  intro L
  induction L with
  | nil =>
    intro _ _ _ n a hi
    have := hi.length_le; simp at this; omega
  | cons x l ih =>
    intro prev cnt h n a hi
    rcases List.infix_cons_iff.1 hi with hp | hi'
    · by_cases hn : n = 0
      · omega
      · exact (runScan_pre (x :: l) prev cnt h n a (by omega) hp).2
    · by_cases hxp : x = prev
      · simp only [runScan, hxp, ↓reduceIte, Bool.and_eq_true] at h
        exact ih prev (cnt + 1) h.2 n a hi'
      · simp only [runScan, hxp, ↓reduceIte, Bool.and_eq_true] at h
        exact ih x 1 h.2 n a hi'

theorem runFast_sound {k : ℕ} : ∀ {L : List ℕ}, runFast k L = true → RunLE k L
  | [], _ => fun n a hi => by have := hi.length_le; simp at this; omega
  | x :: l, h => by
    simp only [runFast, Bool.and_eq_true, decide_eq_true_eq] at h
    intro n a hi
    rcases List.infix_cons_iff.1 hi with hp | hi'
    · cases n with
      | zero => omega
      | succ m =>
        rw [List.replicate_succ] at hp
        obtain ⟨t, ht⟩ := hp
        simp only [List.cons_append, List.cons.injEq] at ht
        obtain ⟨rfl, ht'⟩ := ht
        cases m with
        | zero => omega
        | succ m' =>
          have hpre := (runScan_pre l a 1 h.2 (m' + 1) a (by omega) ⟨t, ht'⟩).1 rfl
          omega
    · exact runScan_sound l x 1 h.2 n a hi'

end StGilbert
