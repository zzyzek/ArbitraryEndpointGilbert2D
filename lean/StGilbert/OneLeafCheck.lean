/-
SPDX-License-Identifier: CC0-1.0
Dedicated to the public domain under CC0 1.0 Universal.
-/
import StGilbert.OneSound
import StGilbert.FastScan

/-!
# One interior end: completeness of the two-path leaf table

For every two-path leaf box (both sides 4..8, even area, `zLeaf`) and every
required situation (`π` next to `(0,0)`, `x` off `π` and the four candidate
port cells, and different colours, or the same colour with `π = (0,0)`),
some colour bit gives ports for which `zLeafT` returns a cover (the stored
row exists, its ports match, and it passes `coverB`). Kernel-checked.
Arrangement `opp` (Z leaf) for `h ≤ w`, the U-turn arrangement for all
`w`, `h`.
-/

namespace StGilbert

def zPiCells : List Cell := [(0, 0), (1, 0), (0, 1)]

def zCellsUV (U V : ℕ) : List Cell := (List.range V).flatMap fun b => (List.range U).map fun a => (a, b)

/-- The second pair of candidate port cells. -/
def zCand2 (opp : Bool) (w h : ℕ) : Cell × Cell :=
  if opp then ((0, h - 1), (1, h - 1)) else ((w - 1, h - 1), (w - 1, h - 2))

/-- A leaf situation that the construction can reach. -/
def zLeafReq (opp : Bool) (w h : ℕ) (pi x : Cell) : Prop :=
  x ≠ pi ∧ x ≠ (w - 1, 0) ∧ x ≠ (w - 1, 1) ∧ x ≠ (zCand2 opp w h).1 ∧ x ≠ (zCand2 opp w h).2 ∧
    (col x = col pi → pi = (0, 0))

instance (opp : Bool) (w h : ℕ) (pi x : Cell) : Decidable (zLeafReq opp w h pi x) := by
  unfold zLeafReq; infer_instance

def zLeafOK (opp : Bool) (w h : ℕ) : Bool :=
  zPiCells.all fun pi => (zCellsUV w h).all fun x =>
    !(decide (zLeafReq opp w h pi x)) ||
      [0, 1].any fun bit => (zLeafT opp w h pi x (zPorts opp w h pi x bit).1 (zPorts opp w h pi x bit).2).isSome

def zLeafShapes (opp : Bool) : List (ℕ × ℕ) :=
  ((List.range 9).flatMap fun w => (List.range 9).map fun h => (w, h)).filter fun s =>
    decide (4 ≤ s.1 ∧ 4 ≤ s.2 ∧ evenB (boxO s.1 s.2) ∧ zLeaf s.1 s.2 ∧ (opp = true → s.2 ≤ s.1))

set_option maxRecDepth 100000 in
theorem zLeafOK_opp : (zLeafShapes true).all (fun s => zLeafOK true s.1 s.2) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem zLeafOK_same : (zLeafShapes false).all (fun s => zLeafOK false s.1 s.2) = true := by decide +kernel

/-- Every stored Z leaf row has blocks of at most 4 moves and turn density
at least 3/10 across its two pieces. -/
def zRowRunOK (w h : ℕ) (row : ℕ × ℕ × Bool × ℕ × ℕ × ℕ) : Bool :=
  let d1 := digits row.2.2.2.1 row.2.2.2.2.1
  let d2 := digits (w * h - row.2.2.2.1 - 2) row.2.2.2.2.2
  decide (row.2.2.2.1 + 2 ≤ w * h) && runFast 4 d1 && runFast 4 d2 &&
    decide (3 * (w * h) ≤ 10 * (turnsL d1 + turnsL d2))

def zTabRunOK (tab : List (ℕ × List (ℕ × ℕ × Bool × ℕ × ℕ × ℕ))) : Bool :=
  tab.all fun kr => kr.2.all (zRowRunOK (kr.1 / 32) (kr.1 % 32))

set_option maxRecDepth 100000 in
theorem tabZo_runOK : zTabRunOK OneLeafData.tabZo = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem tabZs_runOK : zTabRunOK OneLeafData.tabZs = true := by decide +kernel

theorem zLeafT_run_turns {opp : Bool} {w h : ℕ} {pi x p1 p2 : Cell} {z : ZRes}
    (hh : h < 32) (hz : zLeafT opp w h pi x p1 p2 = some z) :
    RunLE 4 (dirs z.1) ∧ RunLE 4 (dirs z.2.1) ∧
      3 * (z.1.length + z.2.1.length) ≤ 10 * (turnsL (dirs z.1) + turnsL (dirs z.2.1)) := by
  have hcov := zLeafT_sound hz
  obtain ⟨hf, -, -⟩ := hcov
  have h1 := (List.forall₂_cons.1 hf).1
  have h2 := (List.forall₂_cons.1 (List.forall₂_cons.1 hf).2).1
  unfold zLeafT at hz
  obtain ⟨e, he0, hres⟩ := Option.bind_eq_some_iff.1 hz
  obtain ⟨rows, hr, he⟩ := Option.bind_eq_some_iff.1 he0
  obtain ⟨l1, l2, hsp, -⟩ := List.lookup_eq_some_iff.1 hr
  obtain ⟨r1, r2, hrsp, -⟩ := List.lookup_eq_some_iff.1 he
  have htab : zTabRunOK (if opp then OneLeafData.tabZo else OneLeafData.tabZs) = true := by
    cases opp
    · exact tabZs_runOK
    · exact tabZo_runOK
  have hkr_mem : (w * 32 + h, rows) ∈ (if opp then OneLeafData.tabZo else OneLeafData.tabZs) := by
    rw [hsp]; simp
  have hrow_mem : (key5 pi x, e) ∈ rows := by rw [hrsp]; simp
  have hkr := List.all_eq_true.1 htab _ hkr_mem
  have hrow := List.all_eq_true.1 hkr _ hrow_mem
  have ew : (w * 32 + h) / 32 = w := by omega
  have eh : (w * 32 + h) % 32 = h := by omega
  rw [ew, eh] at hrow
  simp only [zRowRunOK, Bool.and_eq_true, decide_eq_true_eq] at hrow
  dsimp only at hres
  split_ifs at hres
  all_goals
    cases hres
    have hi1 : ∀ a ∈ digits e.2.2.1 e.2.2.2.1, ∀ b ∈ digits e.2.2.1 e.2.2.2.1,
        dv4 a = dv4 b → a = b := fun a ha b hb h => dv4_inj (digits_lt ha) (digits_lt hb) h
    have hi2 : ∀ a ∈ digits (w * h - e.2.2.1 - 2) e.2.2.2.2,
        ∀ b ∈ digits (w * h - e.2.2.1 - 2) e.2.2.2.2,
        dv4 a = dv4 b → a = b := fun a ha b hb h => dv4_inj (digits_lt ha) (digits_lt hb) h
    refine ⟨?_, ?_, ?_⟩
    · rw [dirs_decode h1.2.2]; exact run_map hi1 (runFast_sound hrow.1.1.2)
    · rw [dirs_decode h2.2.2]; exact run_map hi2 (runFast_sound hrow.1.2)
    · simp only [decode_length]
      rw [turnsL_dirs_decode h1.2.2, turnsL_dirs_decode h2.2.2]
      have hle : e.2.2.1 + 2 ≤ w * h := hrow.1.1.1
      have ht : 3 * (w * h) ≤ 10 * (turnsL (digits e.2.2.1 e.2.2.2.1) +
          turnsL (digits (w * h - e.2.2.1 - 2) e.2.2.2.2)) := hrow.2
      omega

end StGilbert
