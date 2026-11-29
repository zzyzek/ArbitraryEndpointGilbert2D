/-
SPDX-License-Identifier: CC0-1.0
Dedicated to the public domain under CC0 1.0 Universal.
-/
import StGilbert.TwoT
import StGilbert.TwoSound

/-!
# Both ends interior: soundness of the T job

Every path returned by `tCan` is a Hamiltonian path of the box between the
two ends. A sep joins two one-interior paths (`glue2`); a zoom attaches the
corner job on `R2` to the W cover of the quadrant (`gluePeel1`,
`gluePeel2`) and threads the corner job on `R1` between its two paths
(`glue3`); a U-turn joins the two one-interior paths of the right part
(`glueStrip`) and threads the corner job on the left part (`glue3`).
-/

namespace StGilbert.Two

theorem _root_.StGilbert.Cover.start_mem {B : Box} {a b : Cell} {P : List Cell} (h : Cover B [(a, b)] [P]) :
    B.mem a ∧ B.mem b := by
  obtain ⟨hh, hl, -⟩ := h.path
  have ha : a ∈ P := List.mem_of_mem_head? hh
  have hb : b ∈ P := List.mem_of_getLast? hl
  exact ⟨(h.2.2 a).1 (by simpa using ha), (h.2.2 b).1 (by simpa using hb)⟩

theorem tSep_sound {U V : ℕ} {s t : Cell} {c j : ℕ} {P : List Cell}
    (h : tSep U V s t c j = some P) : Cover (boxO U V) [(s, t)] [P] := by
  unfold tSep at h
  split_ifs at h with h1 h2
  · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨P1, hP1, P2, hP2, rfl⟩ := h
    have cL := oneJob_true hP1
    have cR := oneJob_false hP2
    have m1 := cL.start_mem.2
    have m2 := cR.start_mem.1
    simp only [Box.mem] at m1 m2
    exact glue2 cL cR (fun p => by simp only [boxO, Box.mem]; omega)
      (fun p => by simp only [Box.mem]; omega) (by unfold Adj; omega)
  · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨P1, hP1, P2, hP2, rfl⟩ := h
    have cR := oneJob_true hP1
    have cL := oneJob_false hP2
    have m1 := cR.start_mem.2
    have m2 := cL.start_mem.1
    simp only [Box.mem] at m1 m2
    exact glue2 cR cL (fun p => by simp only [boxO, Box.mem]; omega)
      (fun p => by simp only [Box.mem]; omega) (by unfold Adj; omega)

theorem adj_pick_h {x x' y1 y2 k : ℕ} (h : x' + 1 = x ∨ x + 1 = x') :
    Adj (pickC (x, y1) (x, y2) k) (x', (pickC (x, y1) (x, y2) k).2) := by
  rcases pickC_mem (a := (x, y1)) (b := (x, y2)) (k := k) with e | e <;> rw [e] <;>
    (unfold Adj; dsimp only; omega)

theorem adj_pick_v {y y' x1 x2 k : ℕ} (h : y' + 1 = y ∨ y + 1 = y') :
    Adj (pickC (x1, y) (x2, y) k) ((pickC (x1, y) (x2, y) k).1, y') := by
  rcases pickC_mem (a := (x1, y)) (b := (x2, y)) (k := k) with e | e <;> rw [e] <;>
    (unfold Adj; dsimp only; omega)

theorem tZoom_sound {n U V : ℕ} {s t : Cell} {c r : ℕ} {sp a : Bool} {P : List Cell}
    (hW : GoodW (wGo n)) (h : tZoom n U V s t c r sp a = some P) : Cover (boxO U V) [(s, t)] [P] := by
  by_cases hin : s.1 < c ∧ s.2 < r ∧ t.1 < c ∧ t.2 < r
  swap
  · simp [tZoom, hin] at h
  cases sp
  · -- split false: R1 right, R2 top left
    simp only [tZoom, hin, and_self, not_true_eq_false, ↓reduceIte, Option.bind_eq_some_iff,
      Option.map_eq_some_iff] at h
    obtain ⟨P1, hP1, P2, hP2, ⟨z1, z2, f⟩, hz, rfl⟩ := h
    have c1 := cGo_sound hP1
    have c2 := cGo_sound hP2
    have cQ := hW _ _ _ _ _ _ _ _ hz
    unfold WCover at cQ
    have m1 := c1.start_mem
    have m2 := c2.start_mem
    simp only [Box.mem] at m1 m2
    have hp1 : ∀ p, (⟨0, 0, c, V⟩ : Box).mem p ↔ (boxO c r).mem p ∨ (⟨0, r, c, V - r⟩ : Box).mem p :=
      fun p => by simp only [boxO, Box.mem]; omega
    have hd1 : ∀ p, (boxO c r).mem p → ¬ (⟨0, r, c, V - r⟩ : Box).mem p :=
      fun p => by simp only [boxO, Box.mem]; omega
    have hp2 : ∀ p, (boxO U V).mem p ↔ (⟨0, 0, c, V⟩ : Box).mem p ∨ (⟨c, 0, U - c, V⟩ : Box).mem p :=
      fun p => by simp only [boxO, Box.mem]; omega
    have hd2 : ∀ p, (⟨0, 0, c, V⟩ : Box).mem p → ¬ (⟨c, 0, U - c, V⟩ : Box).mem p :=
      fun p => by simp only [Box.mem]; omega
    cases f
    · simp only [zJ, Bool.false_eq_true, ↓reduceIte] at cQ ⊢
      have cS := gluePeel1 cQ c2 hp1 hd1 (adj_pick_v (by omega))
      have := glue3 cS c1 hp2 hd2 (adj_pick_h (by omega)) (adj_pick_h (by omega))
      simpa only [List.append_assoc] using this
    · simp only [zJ, ↓reduceIte] at cQ ⊢
      have cS := gluePeel2 cQ c2 hp1 hd1 (adj_pick_v (by omega)).symm
      have := glue3 cS c1.reverse hp2 hd2 (adj_pick_h (by omega)).symm (adj_pick_h (by omega)).symm
      simpa only [List.append_assoc] using this
  · -- split true: R1 top (full width), R2 bottom right
    simp only [tZoom, hin, and_self, not_true_eq_false, ↓reduceIte, Bool.true_eq_false, Option.bind_eq_some_iff,
      Option.map_eq_some_iff] at h
    obtain ⟨P1, hP1, P2, hP2, ⟨z1, z2, f⟩, hz, rfl⟩ := h
    have c1 := cGo_sound hP1
    have c2 := cGo_sound hP2
    have cQ := hW _ _ _ _ _ _ _ _ hz
    unfold WCover at cQ
    have m1 := c1.start_mem
    have m2 := c2.start_mem
    simp only [Box.mem] at m1 m2
    have hp1 : ∀ p, (⟨0, 0, U, r⟩ : Box).mem p ↔ (boxO c r).mem p ∨ (⟨c, 0, U - c, r⟩ : Box).mem p :=
      fun p => by simp only [boxO, Box.mem]; omega
    have hd1 : ∀ p, (boxO c r).mem p → ¬ (⟨c, 0, U - c, r⟩ : Box).mem p :=
      fun p => by simp only [boxO, Box.mem]; omega
    have hp2 : ∀ p, (boxO U V).mem p ↔ (⟨0, 0, U, r⟩ : Box).mem p ∨ (⟨0, r, U, V - r⟩ : Box).mem p :=
      fun p => by simp only [boxO, Box.mem]; omega
    have hd2 : ∀ p, (⟨0, 0, U, r⟩ : Box).mem p → ¬ (⟨0, r, U, V - r⟩ : Box).mem p :=
      fun p => by simp only [Box.mem]; omega
    cases f
    · simp only [zJ, Bool.false_eq_true, ↓reduceIte] at cQ ⊢
      have cS := gluePeel2 cQ c2 hp1 hd1 (adj_pick_h (by omega)).symm
      have := glue3 cS c1.reverse hp2 hd2 (adj_pick_v (by omega)).symm (adj_pick_v (by omega)).symm
      simpa only [List.append_assoc] using this
    · simp only [zJ, ↓reduceIte] at cQ ⊢
      have cS := gluePeel1 cQ c2 hp1 hd1 (adj_pick_h (by omega))
      have := glue3 cS c1 hp2 hd2 (adj_pick_v (by omega)) (adj_pick_v (by omega))
      simpa only [List.append_assoc] using this

theorem tUturn_sound {U V : ℕ} {s t : Cell} {c r : ℕ} {a : Bool} {P : List Cell}
    (h : tUturn U V s t c r a = some P) : Cover (boxO U V) [(s, t)] [P] := by
  by_cases hin : c ≤ s.1 ∧ c ≤ t.1
  swap
  · simp [tUturn, hin] at h
  simp only [tUturn, hin, and_self, not_true_eq_false, ↓reduceIte, Option.bind_eq_some_iff] at h
  obtain ⟨PC, hPC, h⟩ := h
  have cC := cGo_sound hPC
  have mC := cC.start_mem
  simp only [Box.mem] at mC
  by_cases h1 : s.2 < r ∧ r ≤ t.2
  · simp only [h1, and_self, ↓reduceIte, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨P0, hP0, P1, hP1, rfl⟩ := h
    have c0 := oneJob_true hP0
    have c1 := oneJob_false hP1
    have m0 := c0.start_mem
    have m1 := c1.start_mem
    simp only [Box.mem] at m0 m1
    have hpA : ∀ p, (boxO U V).mem p ↔ (⟨c, 0, U - c, V⟩ : Box).mem p ∨ (⟨0, 0, c, V⟩ : Box).mem p :=
      fun p => by simp only [boxO, Box.mem]; omega
    have hdA : ∀ p, (⟨c, 0, U - c, V⟩ : Box).mem p → ¬ (⟨0, 0, c, V⟩ : Box).mem p :=
      fun p => by simp only [Box.mem]; omega
    have cS := glueStrip c0 c1 (S := ⟨c, 0, U - c, V⟩) (fun p => by simp only [Box.mem]; omega)
      (fun p => by simp only [Box.mem]; omega)
    exact glue3 cS cC hpA hdA (adj_pick_h (x := c) (x' := c - 1) (by omega))
      (adj_pick_h (x := c - 1) (x' := c) (by omega))
  by_cases h2 : t.2 < r ∧ r ≤ s.2
  · have h1' : ¬ (s.2 < r ∧ r ≤ t.2) := h1
    simp only [h1', h2, and_self, ↓reduceIte, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨P1, hP1, P0, hP0, rfl⟩ := h
    have c1 := oneJob_true hP1
    have c0 := oneJob_false hP0
    have m0 := c0.start_mem
    have m1 := c1.start_mem
    simp only [Box.mem] at m0 m1
    have hpA : ∀ p, (boxO U V).mem p ↔ (⟨c, 0, U - c, V⟩ : Box).mem p ∨ (⟨0, 0, c, V⟩ : Box).mem p :=
      fun p => by simp only [boxO, Box.mem]; omega
    have hdA : ∀ p, (⟨c, 0, U - c, V⟩ : Box).mem p → ¬ (⟨0, 0, c, V⟩ : Box).mem p :=
      fun p => by simp only [Box.mem]; omega
    have cS := glueStrip c1 c0 (S := ⟨c, 0, U - c, V⟩) (fun p => by simp only [Box.mem]; omega)
      (fun p => by simp only [Box.mem]; omega)
    exact glue3 cS cC.reverse hpA hdA (adj_pick_h (x := c - 1) (x' := c) (by omega)).symm
      (adj_pick_h (x := c) (x' := c - 1) (by omega)).symm
  · simp [h1, h2] at h

theorem tRun_sound {n U V : ℕ} {s t : Cell} {st : TStep} {P : List Cell}
    (hs : (boxO U V).mem s) (ht : (boxO U V).mem t) (h : tRun n U V s t st = some P) :
    Cover (boxO U V) [(s, t)] [P] := by
  unfold tRun at h
  obtain ⟨Q, hQ, rfl⟩ := Option.map_eq_some_iff.1 h
  have cQ : Cover (boxO (fU (boxO U V) st.frame.2) (fV (boxO U V) st.frame.2))
      [(ffr (boxO U V) st.frame.1 st.frame.2 s, ffr (boxO U V) st.frame.1 st.frame.2 t)] [Q] := by
    cases st with
    | sep sw c j => exact tSep_sound hQ
    | zoom k c r sp a => exact tZoom_sound (wGo_sound n) hQ
    | uturn k sw c r a => exact tUturn_sound hQ
  have := Cover.frame (B := boxO U V) st.frame.1 st.frame.2 cQ
  simpa only [List.map_cons, List.map_nil, fto_ffr hs, fto_ffr ht] using this

theorem tCan_sound {U V : ℕ} {s t : Cell} {P : List Cell} (h : tCan U V s t = some P) :
    Cover (boxO U V) [(s, t)] [P] := by
  unfold tCan at h
  split_ifs at h with hm
  obtain ⟨st, -, hst⟩ := List.exists_of_findSome?_eq_some h
  exact tRun_sound hm.1 hm.2 hst

end StGilbert.Two
