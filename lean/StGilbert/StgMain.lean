/-
SPDX-License-Identifier: CC0-1.0
Dedicated to the public domain under CC0 1.0 Universal.
-/
import StGilbert.DilPath
import StGilbert.RunsPath

/-!
# The st-Gilbert path: main theorem

`stgPath_main`: on every box with both sides at least 4 and aspect at most
9/4, for any two distinct colour-compatible cells `s`, `t`, `stgPath B s t`

1. is a Hamiltonian path of the box from `s` to `t`;
2. has every straight run of at most 42 cells (at most 41 equal consecutive
   moves);
3. has dilation at most 56: for every segment `S` with ends `x`, `y`,
   the squared Euclidean distance of `x` and `y` is at most `56 · |S|`
   (under 10× the classic 2D Hilbert dilation constant 6).

On boxes with both sides at least 20 the path is the rules' path, with runs
of at most 22 cells (`stgPath_runs`); on smaller boxes `min ≤ 19, max ≤ 42`,
so the Euclidean diameter is at most `√(18² + 41²) < 45 ≤ 56`.

Not covered: boxes with aspect above 9/4.
-/

namespace StGilbert

open Two

theorem small_sides {B : Box} (hw : 4 ≤ B.w) (hh : 4 ≤ B.h) (h1 : 4 * B.w ≤ 9 * B.h)
    (h2 : 4 * B.h ≤ 9 * B.w) (hs : ¬ (20 ≤ B.w ∧ 20 ≤ B.h)) :
    (B.w - 1) ^ 2 + (B.h - 1) ^ 2 ≤ 45 ^ 2 ∧ B.w ≤ 42 ∧ B.h ≤ 42 := by
  have h42 : B.w ≤ 42 ∧ B.h ≤ 42 := by omega
  refine ⟨?_, h42.1, h42.2⟩
  rcases (by omega : B.w ≤ 19 ∨ B.h ≤ 19) with h | h
  · calc (B.w - 1) ^ 2 + (B.h - 1) ^ 2 ≤ 18 ^ 2 + 41 ^ 2 :=
          Nat.add_le_add (Nat.pow_le_pow_left (by omega) 2) (Nat.pow_le_pow_left (by omega) 2)
      _ ≤ 45 ^ 2 := by norm_num
  · calc (B.w - 1) ^ 2 + (B.h - 1) ^ 2 ≤ 41 ^ 2 + 18 ^ 2 :=
          Nat.add_le_add (Nat.pow_le_pow_left (by omega) 2) (Nat.pow_le_pow_left (by omega) 2)
      _ ≤ 45 ^ 2 := by norm_num

/-- **Runs of the st-Gilbert path** on every box with sides at least 4 and
aspect at most 9/4: at most 41 equal consecutive moves. -/
theorem stgPath_runs_all {B : Box} {s t : Cell} (hw : 4 ≤ B.w) (hh : 4 ≤ B.h)
    (h1 : 4 * B.w ≤ 9 * B.h) (h2 : 4 * B.h ≤ 9 * B.w) (hs : B.mem s) (ht : B.mem t) (hst : s ≠ t)
    (hc : Compat B s t) : RunLE 41 (dirs (stgPath B s t)) := by
  by_cases hb : 20 ≤ B.w ∧ 20 ≤ B.h
  · exact (stgPath_runs hb.1 hb.2 h1 h2 hs ht hst hc).mono (by norm_num)
  · have hcov := stgPath_spec hw hh hs ht hst hc
    obtain ⟨-, hch, hm⟩ := cover1_facts hcov
    have hsm := small_sides hw hh h1 h2 hb
    exact (rbp_box hch hm (by omega) (by omega)).2.1

/-- **Dilation of the st-Gilbert path** (Euclidean) on every box with sides at
least 4 and aspect at most 9/4. -/
theorem stgPath_dil_all {B : Box} {s t : Cell} (hw : 4 ≤ B.w) (hh : 4 ≤ B.h)
    (h1 : 4 * B.w ≤ 9 * B.h) (h2 : 4 * B.h ≤ 9 * B.w) (hs : B.mem s) (ht : B.mem t) (hst : s ≠ t)
    (hc : Compat B s t) : SegB 56 (stgPath B s t) := by
  by_cases hb : 20 ≤ B.w ∧ 20 ≤ B.h
  · exact stgPath_dil hb.1 hb.2 h1 h2 hs ht hst hc
  · have hcov := stgPath_spec hw hh hs ht hst hc
    obtain ⟨-, hch, hm⟩ := cover1_facts hcov
    have hsm := small_sides hw hh h1 h2 hb
    exact (segB_box_euclid hch hm hsm.1).mono (by norm_num)

/-- **The st-Gilbert path** on every box with both sides at least 4 and
aspect at most 9/4, between any two distinct colour-compatible cells: a
Hamiltonian path; every straight run has at most 42 cells; every segment `S`
with ends `x`, `y` has squared Euclidean distance of `x` and `y` at most
`56 · |S|`. -/
theorem stgPath_main {B : Box} {s t : Cell} (hw : 4 ≤ B.w) (hh : 4 ≤ B.h)
    (h1 : 4 * B.w ≤ 9 * B.h) (h2 : 4 * B.h ≤ 9 * B.w) (hs : B.mem s) (ht : B.mem t) (hst : s ≠ t)
    (hc : Compat B s t) :
    Cover B [(s, t)] [stgPath B s t] ∧ RunLE 41 (dirs (stgPath B s t)) ∧
      ∀ S, S <:+: stgPath B s t → ∀ x y, S.head? = some x → S.getLast? = some y →
        ((x.1 : ℤ) - y.1) ^ 2 + ((x.2 : ℤ) - y.2) ^ 2 ≤ 56 * S.length := by
  refine ⟨stgPath_spec hw hh hs ht hst hc, stgPath_runs_all hw hh h1 h2 hs ht hst hc, ?_⟩
  intro S hS x y hx hy
  have h := stgPath_dil_all hw hh h1 h2 hs ht hst hc S hS x y hx hy
  rw [← d2sq_eq_euclid]
  exact_mod_cast h

end StGilbert
