/-
SPDX-License-Identifier: CC0-1.0
Dedicated to the public domain under CC0 1.0 Universal.
-/
import StGilbert.General
import StGilbert.FastScan
import Mathlib.Tactic.IntervalCases

/-!
# Straight runs and turn density of `tabG`

Kernel checks (one theorem per shape) that every entry of `GLeafData.tabG`
has blocks of at most 4 moves (`runFast 4`) and turn density at least 3/10
(`3 * (w * h) ≤ 10 * turnsL d`).
-/

namespace StGilbert

def gRunShape (w h : ℕ) : Bool :=
  match GLeafData.tabG.lookup (w * 32 + h) with
  | none => false
  | some rows =>
    rows.all fun e =>
      let d := digits (w * h - 1) e.2
      runFast 4 d && decide (3 * (w * h) ≤ 10 * turnsL d)

theorem grun_4_4 : gRunShape 4 4 = true := by decide +kernel
theorem grun_5_4 : gRunShape 5 4 = true := by decide +kernel
theorem grun_5_5 : gRunShape 5 5 = true := by decide +kernel
theorem grun_6_4 : gRunShape 6 4 = true := by decide +kernel
theorem grun_6_5 : gRunShape 6 5 = true := by decide +kernel
theorem grun_6_6 : gRunShape 6 6 = true := by decide +kernel
theorem grun_7_4 : gRunShape 7 4 = true := by decide +kernel
theorem grun_7_5 : gRunShape 7 5 = true := by decide +kernel
theorem grun_7_6 : gRunShape 7 6 = true := by decide +kernel
theorem grun_7_7 : gRunShape 7 7 = true := by decide +kernel
theorem grun_8_4 : gRunShape 8 4 = true := by decide +kernel
theorem grun_8_5 : gRunShape 8 5 = true := by decide +kernel
theorem grun_8_6 : gRunShape 8 6 = true := by decide +kernel
theorem grun_8_7 : gRunShape 8 7 = true := by decide +kernel
theorem grun_9_4 : gRunShape 9 4 = true := by decide +kernel
theorem grun_9_5 : gRunShape 9 5 = true := by decide +kernel
theorem grun_9_6 : gRunShape 9 6 = true := by decide +kernel
theorem grun_9_7 : gRunShape 9 7 = true := by decide +kernel

theorem gRunShape_ok {w h : ℕ} (h4 : 4 ≤ h) (hhw : h ≤ w) (hl : w ≤ 7 ∨ (w ≤ 9 ∧ h ≤ 7)) :
    gRunShape w h = true := by
  have hw4 : 4 ≤ w := by omega
  by_cases h7 : w ≤ 7
  · interval_cases w <;> interval_cases h
    exacts [grun_4_4, grun_5_4, grun_5_5, grun_6_4, grun_6_5, grun_6_6, grun_7_4, grun_7_5,
      grun_7_6, grun_7_7]
  · have hw : w = 8 ∨ w = 9 := by omega
    have hh : h ≤ 7 := by omega
    rcases hw with rfl | rfl <;> interval_cases h
    exacts [grun_8_4, grun_8_5, grun_8_6, grun_8_7, grun_9_4, grun_9_5, grun_9_6, grun_9_7]

theorem tabT_keys_ge : GLeafData.tabT.all (fun kr => decide (549 ≤ kr.1)) = true := by
  decide +kernel

theorem tabT_lookup_none {w h : ℕ} (hw : w ≤ 9) (hh : h ≤ 9) :
    GLeafData.tabT.lookup (w * 32 + h) = none := by
  cases hl : GLeafData.tabT.lookup (w * 32 + h) with
  | none => rfl
  | some rows =>
    obtain ⟨l1, l2, hsp, -⟩ := List.lookup_eq_some_iff.1 hl
    have hmem : (w * 32 + h, rows) ∈ GLeafData.tabT := by rw [hsp]; simp
    have hge := List.all_eq_true.1 tabT_keys_ge _ hmem
    simp only [decide_eq_true_eq] at hge
    omega

theorem tabG_keys_ok :
    GLeafData.tabG.all (fun kr =>
      decide (4 ≤ kr.1 % 32 ∧ kr.1 % 32 ≤ kr.1 / 32 ∧
        (kr.1 / 32 ≤ 7 ∨ (kr.1 / 32 ≤ 9 ∧ kr.1 % 32 ≤ 7)))) = true := by
  decide +kernel

theorem look5_run_turns {w h : ℕ} {a b : Cell} {m : ℕ} (hw : w ≤ 9) (hh : h ≤ 9)
    (hm : look5 w h a b = some m) :
    runFast 4 (digits (w * h - 1) m) = true ∧ 3 * (w * h) ≤ 10 * turnsL (digits (w * h - 1) m) := by
  unfold look5 at hm
  rw [tabT_lookup_none hw hh] at hm
  have hm' : ((GLeafData.tabG.lookup (w * 32 + h)).bind fun rows => rows.lookup (key5 a b)) = some m := by
    cases h1 : (GLeafData.tabG.lookup (w * 32 + h)).bind (fun rows => rows.lookup (key5 a b)) with
    | none => rw [h1] at hm; simp at hm
    | some v => rw [h1] at hm; simpa using hm
  obtain ⟨rows, hr, hm⟩ := Option.bind_eq_some_iff.1 hm'
  obtain ⟨l1, l2, hsp, -⟩ := List.lookup_eq_some_iff.1 hr
  have hmem : (w * 32 + h, rows) ∈ GLeafData.tabG := by rw [hsp]; simp
  have hok := List.all_eq_true.1 tabG_keys_ok _ hmem
  simp only [decide_eq_true_eq] at hok
  have ew : (w * 32 + h) / 32 = w := by omega
  have eh : (w * 32 + h) % 32 = h := by omega
  rw [ew, eh] at hok
  have hsh := gRunShape_ok hok.1 hok.2.1 hok.2.2
  unfold gRunShape at hsh
  rw [hr] at hsh
  simp only [List.all_eq_true] at hsh
  obtain ⟨r1, r2, hrsp, -⟩ := List.lookup_eq_some_iff.1 hm
  have hrmem : (key5 a b, m) ∈ rows := by rw [hrsp]; simp
  have he := hsh _ hrmem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at he
  exact he

theorem decode_runFast4 {n : ℕ} {p : Cell} {m : ℕ} (hc : (decode n p m).IsChain Adj)
    (hrun : runFast 4 (digits n m) = true) : RunLE 4 (dirs (decode n p m)) := by
  have hi : ∀ x ∈ digits n m, ∀ y ∈ digits n m, dv4 x = dv4 y → x = y :=
    fun x hx y hy h => dv4_inj (digits_lt hx) (digits_lt hy) h
  rw [dirs_decode hc]
  exact run_map hi (runFast_sound hrun)

theorem look5_pos {w h : ℕ} {a b : Cell} {m : ℕ} (hw : w ≤ 9) (hh : h ≤ 9)
    (hm : look5 w h a b = some m) : 1 ≤ w * h := by
  unfold look5 at hm
  rw [tabT_lookup_none hw hh] at hm
  have hm' : ((GLeafData.tabG.lookup (w * 32 + h)).bind fun rows => rows.lookup (key5 a b)) = some m := by
    cases h1 : (GLeafData.tabG.lookup (w * 32 + h)).bind (fun rows => rows.lookup (key5 a b)) with
    | none => rw [h1] at hm; simp at hm
    | some v => rw [h1] at hm; simpa using hm
  obtain ⟨rows, hrl, -⟩ := Option.bind_eq_some_iff.1 hm'
  obtain ⟨l1, l2, hsp, -⟩ := List.lookup_eq_some_iff.1 hrl
  have hmem : (w * 32 + h, rows) ∈ GLeafData.tabG := by rw [hsp]; simp
  have hok := List.all_eq_true.1 tabG_keys_ok _ hmem
  simp only [decide_eq_true_eq] at hok
  have ew : (w * 32 + h) / 32 = w := by omega
  have eh : (w * 32 + h) % 32 = h := by omega
  rw [ew, eh] at hok
  nlinarith [hok.1, hok.2.1]

theorem leafRel_run_turns {w h : ℕ} {a b : Cell} {P : List Cell} (hw : w ≤ 9) (hh : h ≤ 9)
    (hrel : leafRel w h a b = some P) (hc : P.IsChain Adj) :
    RunLE 4 (dirs P) ∧ 3 * P.length ≤ 10 * turnsL (dirs P) := by
  unfold leafRel at hrel
  split_ifs at hrel with hord
  · obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.1 hrel
    obtain ⟨hr, ht⟩ := look5_run_turns hw hh hm
    refine ⟨decode_runFast4 hc hr, ?_⟩
    rw [decode_length, turnsL_dirs_decode hc]
    have hne := look5_pos hw hh hm
    omega
  · obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.1 hrel
    obtain ⟨hr, ht⟩ := look5_run_turns hw hh hm
    have hc' : (decode (w * h - 1) b m).IsChain Adj :=
      (List.isChain_reverse.1 hc).imp (fun _ _ h => h.symm)
    refine ⟨?_, ?_⟩
    · rw [dirs_reverse]
      exact run_reverse (run_map (fun x _ y _ e => dneg_injective e) (decode_runFast4 hc' hr))
    · rw [List.length_reverse, decode_length, turnsL_dirs_reverse, turnsL_dirs_decode hc']
      have hne := look5_pos hw hh hm
      omega

theorem leafG_run_turns {B : Box} {a b : Cell} {P : List Cell} (hw : B.w ≤ 9) (hh : B.h ≤ 9)
    (hrel : leafG B a b = some P) :
    RunLE 4 (dirs P) ∧ 3 * P.length ≤ 10 * turnsL (dirs P) := by
  unfold leafG at hrel
  obtain ⟨Q, hQ, hcb⟩ := Option.bind_eq_some_iff.1 hrel
  split_ifs at hcb with hok
  cases hcb
  have hcov := coverB_sound hok
  have hch := hcov.path.2.2
  unfold leafCandG at hQ
  split_ifs at hQ with hhw
  · obtain ⟨R, hR, rfl⟩ := Option.map_eq_some_iff.1 hQ
    have hfg : ∀ x ∈ R, ∀ y ∈ R, dvec (tr (B.x0, B.y0) x) (tr (B.x0, B.y0) y) = id (dvec x y) :=
      fun _ _ _ _ => by unfold dvec tr; ext <;> simp
    have hchR : R.IsChain Adj := by
      have h1 : ∀ p q, Adj (tr (B.x0, B.y0) p) (tr (B.x0, B.y0) q) → Adj p q := by
        intro p q ha; unfold Adj at ha ⊢; unfold tr at ha; simp only at ha; omega
      exact (List.isChain_map (tr (B.x0, B.y0))).1 hch |>.imp h1
    obtain ⟨hr, ht⟩ := leafRel_run_turns hw hh hR hchR
    refine ⟨?_, ?_⟩
    · rw [dirs_map hfg, List.map_id]; exact hr
    · rw [List.length_map, turnsL_dirs_map hfg Function.injective_id]; exact ht
  · obtain ⟨R, hR, rfl⟩ := Option.map_eq_some_iff.1 hQ
    have hfg : ∀ x ∈ R, ∀ y ∈ R,
        dvec (x.2 + B.x0, x.1 + B.y0) (y.2 + B.x0, y.1 + B.y0) = Prod.swap (dvec x y) :=
      fun _ _ _ _ => by unfold dvec; ext <;> simp
    have hchR : R.IsChain Adj := by
      have h1 : ∀ p q : Cell, Adj (p.2 + B.x0, p.1 + B.y0) (q.2 + B.x0, q.1 + B.y0) → Adj p q := by
        intro p q ha; unfold Adj at ha ⊢; simp only at ha; omega
      exact (List.isChain_map (fun p : Cell => (p.2 + B.x0, p.1 + B.y0))).1 hch |>.imp h1
    obtain ⟨hr, ht⟩ := leafRel_run_turns hh hw hR hchR
    refine ⟨?_, ?_⟩
    · rw [dirs_map hfg]; exact run_map (fun x _ y _ e => Prod.swap_injective e) hr
    · rw [List.length_map, turnsL_dirs_map hfg Prod.swap_injective]; exact ht

end StGilbert
