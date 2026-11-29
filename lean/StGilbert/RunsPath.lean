/-
SPDX-License-Identifier: CC0-1.0
Dedicated to the public domain under CC0 1.0 Universal.
-/
import StGilbert.RunsTwo
import StGilbert.Path

/-!
# Straight runs of the st-Gilbert path

* `stgRules_runs`: every path the rules return (any box, any ends) has at
  most 36 equal consecutive moves, so every straight run has at most 37
  cells.
* `stgPath_runs`: on boxes with sides at least 20 and aspect at most 9/4,
  the same for `stgPath` (it is the rules' path there).

Where `stgPath` uses the IPS path `ipsBox` (boxes with a side below 20),
runs are bounded by the box size (`stgPath_runs_all` in `StgMain.lean`).
-/

namespace StGilbert

open Two

theorem run_le_mono {k k' : ℕ} {P : List Cell} (h : RunLE k (dirs P)) (hk : k ≤ k') :
    RunLE k' (dirs P) := h.mono hk

/-- **Runs of the rules' paths**: every block of equal moves has at most 21
moves. -/
theorem stgRules_runs {B : Box} {s t : Cell} {P : List Cell} (h : stgRules B s t = some P) :
    RunLE 21 (dirs P) := by
  unfold stgRules at h
  split_ifs at h with hinv h1 h2
  · cases h; exact (stPath_runs hinv).1.mono (by norm_num)
  · exact (onePath_runs h).2.1.mono (by norm_num)
  · obtain ⟨P0, h0, rfl⟩ := Option.map_eq_some_iff.1 h
    exact (rbp_reverse (onePath_runs h0)).2.1.mono (by norm_num)
  · obtain ⟨Q, hQ, rfl⟩ := Option.map_eq_some_iff.1 h
    have := tCan_runs hQ
    have e : dirs (Q.map (tr (B.x0, B.y0))) = (dirs Q).map id :=
      dirs_map (fun x _ y _ => by unfold dvec tr; ext <;> simp)
    rw [e, List.map_id]
    exact this

/-- **Runs of the st-Gilbert path** on boxes with sides at least 20 and
aspect at most 9/4: every straight run has at most 22 cells (at most 21
equal consecutive moves). -/
theorem stgPath_runs {B : Box} {s t : Cell} (hw : 20 ≤ B.w) (hh : 20 ≤ B.h)
    (h1 : 4 * B.w ≤ 9 * B.h) (h2 : 4 * B.h ≤ 9 * B.w) (hs : B.mem s) (ht : B.mem t) (hst : s ≠ t)
    (hc : Compat B s t) : RunLE 21 (dirs (stgPath B s t)) :=
  stgRules_runs (stgPath_rules hw hh h1 h2 hs ht hst hc)

end StGilbert
