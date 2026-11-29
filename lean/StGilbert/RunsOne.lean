/-
SPDX-License-Identifier: CC0-1.0
Dedicated to the public domain under CC0 1.0 Universal.
-/
import StGilbert.RunsGen
import StGilbert.OneMain
import StGilbert.GLeafRuns

/-!
# Straight runs of the one-interior construction

Block bounds (`RBP p r q c`, moves) of the paths `onePath` builds:

* S paths (from `π` to `x`): `RBP 17 27 18 8`;
* Z results: first path (from `π` to a port) `RBP 17 27 17 7`, second path
  (from a port to `x`) `RBP 17 27 18 8`.

The last block (at `x`) is a leaf block (at most 8 moves), or a corner job's
last block after a constant piece (`8 + 1 + 9`), or a Z first path's last
block and one move (`17 + 1`).

Corner jobs have `RunInv` (`RBP 9 19 9 0`, not constant); leaves are paths
in boxes with sides at most 9 (`rbp_box`). A first block of 17 is a straight
leaf piece of at most 7 moves, the junction and the first block of a corner
job. Main theorem: `onePath_runs`.
-/

namespace StGilbert

/-! ## Joins with corner pieces -/

theorem ne_nil_of_head {P : List Cell} {a : Cell} (h : P.head? = some a) : P ≠ [] := by
  rintro rfl; simp at h

theorem getLast?_some {P : List Cell} (h : P ≠ []) : ∃ u, P.getLast? = some u :=
  ⟨_, List.getLast?_eq_some_getLast h⟩

theorem head?_some {P : List Cell} (h : P ≠ []) : ∃ v, P.head? = some v := by
  cases P with
  | nil => exact absurd rfl h
  | cons p _ => exact ⟨p, rfl⟩

/-- Any piece followed by a corner piece. -/
theorem rbp_xc {p1 r1 q1 c1 : ℕ} {P Q : List Cell} (hP : RBP p1 r1 q1 c1 P) (hQ : RunInv Q)
    (h1 : P ≠ []) (h2 : Q ≠ []) :
    RBP (max p1 (c1 + 6)) (max r1 (max 11 (q1 + 6))) 5 0 (P ++ Q) := by
  obtain ⟨u, hu⟩ := getLast?_some h1
  obtain ⟨v, hv⟩ := head?_some h2
  exact rbp_join hP (rbp_of_runInv hQ) hu hv (by omega) (by omega) (by omega) (by omega)
    (fun _ => by omega) (le_refl _) (fun h => absurd hQ.2.2.2 h) (fun _ h => absurd hQ.2.2.2 h)

/-- A corner piece followed by any piece. -/
theorem rbp_cx {p2 r2 q2 c2 : ℕ} {P Q : List Cell} (hP : RunInv P) (hQ : RBP p2 r2 q2 c2 Q)
    (h1 : P ≠ []) (h2 : Q ≠ []) :
    RBP 5 (max 11 (max r2 (p2 + 6))) (max q2 (c2 + 6)) 0 (P ++ Q) := by
  obtain ⟨u, hu⟩ := getLast?_some h1
  obtain ⟨v, hv⟩ := head?_some h2
  exact rbp_join (rbp_of_runInv hP) hQ hu hv (by omega) (by omega) (by omega) (le_refl _)
    (fun h => absurd hP.2.2.2 h) (by omega) (fun _ => by omega) (fun h => absurd hP.2.2.2 h)

/-- Any two pieces. -/
theorem rbp_xx {p1 r1 q1 c1 p2 r2 q2 c2 : ℕ} {P Q : List Cell} (hP : RBP p1 r1 q1 c1 P)
    (hQ : RBP p2 r2 q2 c2 Q) (h1 : P ≠ []) (h2 : Q ≠ []) :
    RBP (max p1 (c1 + 1 + p2)) (max r1 (max r2 (q1 + 1 + p2))) (max q2 (q1 + 1 + c2))
      (c1 + 1 + c2) (P ++ Q) := by
  obtain ⟨u, hu⟩ := getLast?_some h1
  obtain ⟨v, hv⟩ := head?_some h2
  exact rbp_join hP hQ hu hv (by omega) (by omega) (by omega) (by omega) (fun _ => by omega)
    (by omega) (fun _ => by omega) (fun _ _ => le_refl _)

theorem RunInv.ne_nil {P : List Cell} (h : RunInv P) : P ≠ [] := by
  rintro rfl
  obtain ⟨x, hx, -⟩ := h.2.2.2
  simp [dirs] at hx

theorem cGo_runs {B : Box} {a b : Cell} {P : List Cell} (h : cGo B a b = some P) : RunInv P := by
  unfold cGo at h
  split_ifs at h with hi
  cases h
  exact stPath_runs hi

/-! ## Facts from covers -/

theorem cover1_facts {B : Box} {a b : Cell} {P : List Cell} (h : Cover B [(a, b)] [P]) :
    P ≠ [] ∧ P.IsChain Adj ∧ ∀ p ∈ P, B.mem p := by
  obtain ⟨hf, -, hm⟩ := h
  have hp := (List.forall₂_cons.1 hf).1
  exact ⟨ne_nil_of_head hp.1, hp.2.2, fun p hp' => (hm p).1 (by simpa using hp')⟩

theorem cover2_facts {B : Box} {a1 b1 a2 b2 : Cell} {P1 P2 : List Cell}
    (h : Cover B [(a1, b1), (a2, b2)] [P1, P2]) :
    P1 ≠ [] ∧ P2 ≠ [] ∧ P1.IsChain Adj ∧ P2.IsChain Adj ∧ (∀ p ∈ P1, B.mem p) ∧
      (∀ p ∈ P2, B.mem p) := by
  obtain ⟨hf, -, hm⟩ := h
  have h1 := (List.forall₂_cons.1 hf).1
  have h2 := (List.forall₂_cons.1 (List.forall₂_cons.1 hf).2).1
  exact ⟨ne_nil_of_head h1.1, ne_nil_of_head h2.1, h1.2.2, h2.2.2,
    fun p hp => (hm p).1 (by simp [hp]), fun p hp => (hm p).1 (by simp [hp])⟩

theorem zcover_facts {Q : Box} {pi x e1 e2 : Cell} {z : ZRes} (h : ZCover Q pi x e1 e2 z) :
    z.1 ≠ [] ∧ z.2.1 ≠ [] ∧ z.1.IsChain Adj ∧ z.2.1.IsChain Adj ∧ (∀ p ∈ z.1, Q.mem p) ∧
      (∀ p ∈ z.2.1, Q.mem p) := by
  unfold ZCover zJ at h
  exact cover2_facts h

/-! ## Frames -/

/-- The move map of the frame `(k, sw)`. -/
def fdir (k : Bool × Bool) (sw : Bool) (d : ℤ × ℤ) : ℤ × ℤ :=
  let e := if sw then d.swap else d
  (cond k.1 (-e.1) e.1, cond k.2 (-e.2) e.2)

theorem fdir_inj (k : Bool × Bool) (sw : Bool) : Function.Injective (fdir k sw) := by
  intro d e h
  obtain ⟨k1, k2⟩ := k
  unfold fdir at h
  cases k1 <;> cases k2 <;> cases sw <;>
    simp only [Bool.cond_true, Bool.cond_false, Prod.mk.injEq, neg_inj, ↓reduceIte,
      Bool.false_eq_true, Prod.fst_swap, Prod.snd_swap] at h <;>
    exact Prod.ext (by omega) (by omega)

theorem dvec_fto {B : Box} {k : Bool × Bool} {sw : Bool} {p q : Cell}
    (hp : (boxO (fU B sw) (fV B sw)).mem p) (hq : (boxO (fU B sw) (fV B sw)).mem q) :
    dvec (fto B k sw p) (fto B k sw q) = fdir k sw (dvec p q) := by
  obtain ⟨k1, k2⟩ := k
  obtain ⟨px, py⟩ := p
  obtain ⟨qx, qy⟩ := q
  simp only [boxO, Box.mem, fU, fV] at hp hq
  unfold fto dvec fdir
  cases k1 <;> cases k2 <;> cases sw <;>
    simp only [Bool.cond_true, Bool.cond_false, ↓reduceIte, Bool.false_eq_true, Prod.fst_swap,
      Prod.snd_swap] at hp hq ⊢ <;>
    ext <;> simp only <;> omega

theorem rbp_fto {B : Box} {k : Bool × Bool} {sw : Bool} {p r q c : ℕ} {P : List Cell}
    (h : RBP p r q c P) (hP : ∀ x ∈ P, (boxO (fU B sw) (fV B sw)).mem x) :
    RBP p r q c (P.map (fto B k sw)) :=
  rbp_map h (fun x hx y hy => dvec_fto (hP x hx) (hP y hy)) (fdir_inj k sw)

/-! ## S and Z steps -/

/-- The block bounds of S paths. -/
def GoodSR (go : Box → Cell → Cell → Option (List Cell)) : Prop :=
  ∀ B pi x P, go B pi x = some P → RBP 10 16 11 5 P

/-- The block bounds of Z results. -/
def GoodZR (goZ : Box → Cell → Cell → Cell → Cell → Option ZRes) : Prop :=
  ∀ Q pi x e1 e2 z, goZ Q pi x e1 e2 = some z → RBP 10 11 5 4 z.1 ∧ RBP 10 16 11 5 z.2.1

theorem reverse_ne_nil {P : List Cell} (h : P ≠ []) : P.reverse ≠ [] := by simpa using h

theorem append_ne_nil {P Q : List Cell} (h : P ≠ []) : P ++ Q ≠ [] := by simp [h]

theorem rbp_leafZ {opp : Bool} {w h : ℕ} {pi x p1 p2 : Cell} {z : ZRes} (hl : zLeaf w h)
    (hz : zLeafT opp w h pi x p1 p2 = some z) : RBP 4 4 4 4 z.1 ∧ RBP 4 4 4 4 z.2.1 := by
  have hh : h < 32 := by unfold zLeaf at hl; omega
  obtain ⟨r1, r2, -⟩ := zLeafT_run_turns hh hz
  exact ⟨rb_of_run r1, rb_of_run r2⟩

section
variable {go : Box → Cell → Cell → Option (List Cell)}
  {goZ : Box → Cell → Cell → Cell → Cell → Option ZRes}

theorem sZoomBit_runs (hz : GoodZ goZ) (hzr : GoodZR goZ) {U V : ℕ} {pi x : Cell} {c r a : ℕ}
    {P : List Cell} (h : sZoomBit goZ U V pi x c r a = some P) : RBP 10 16 11 5 P := by
  unfold sZoomBit at h
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨PR, hPR, PT, hPT, z, hzz, rfl⟩ := h
  have rR := cGo_runs hPR
  have rT := cGo_runs hPT
  obtain ⟨r1, r2⟩ := hzr _ _ _ _ _ _ hzz
  obtain ⟨n1, n2, -⟩ := zcover_facts (hz _ _ _ _ _ _ hzz)
  split_ifs
  · have a := rbp_cx rR.reverse r2 (reverse_ne_nil rR.ne_nil) n2
    have b := rbp_cx rT.reverse a (reverse_ne_nil rT.ne_nil) (append_ne_nil (reverse_ne_nil rR.ne_nil))
    have d := rbp_xx r1 b n1 (append_ne_nil (reverse_ne_nil rT.ne_nil))
    simpa only [List.append_assoc] using
      d.mono (p' := 10) (r' := 16) (q' := 11) (c' := 5) (by decide) (by decide) (by decide) (by decide)
  · have a := rbp_cx rT r2 rT.ne_nil n2
    have b := rbp_cx rR a rR.ne_nil (append_ne_nil rT.ne_nil)
    have d := rbp_xx r1 b n1 (append_ne_nil rR.ne_nil)
    simpa only [List.append_assoc] using
      d.mono (p' := 10) (r' := 16) (q' := 11) (c' := 5) (by decide) (by decide) (by decide) (by decide)

theorem sUturnBit_runs {U V : ℕ} {pi x : Cell} {c a : ℕ} {P : List Cell} (hl : zLeaf c V)
    (h : sUturnBit U V pi x c a = some P) : RBP 10 16 11 5 P := by
  unfold sUturnBit at h
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨PR, hPR, z, hzz, rfl⟩ := h
  have rR := cGo_runs hPR
  have hc := zLeafT_sound hzz
  obtain ⟨r1, r2⟩ := rbp_leafZ hl hzz
  obtain ⟨n1, n2, -⟩ := zcover_facts hc
  split_ifs
  · have a := rbp_cx rR.reverse r2 (reverse_ne_nil rR.ne_nil) n2
    have d := rbp_xx r1 a n1 (append_ne_nil (reverse_ne_nil rR.ne_nil))
    simpa only [List.append_assoc] using
      d.mono (p' := 10) (r' := 16) (q' := 11) (c' := 5) (by decide) (by decide) (by decide) (by decide)
  · have a := rbp_cx rR r2 rR.ne_nil n2
    have d := rbp_xx r1 a n1 (append_ne_nil rR.ne_nil)
    simpa only [List.append_assoc] using
      d.mono (p' := 10) (r' := 16) (q' := 11) (c' := 5) (by decide) (by decide) (by decide) (by decide)

theorem sRun_runs (hg : GoodS go) (hz : GoodZ goZ) (hgr : GoodSR go) (hzr : GoodZR goZ)
    {U V : ℕ} {pi x : Cell} {s : SStep} {P : List Cell} (hv : sValid U V pi x s)
    (h : sRun go goZ U V pi x s = some P) : RBP 10 16 11 5 P := by
  cases s with
  | sep c j =>
    unfold sRun at h
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨P1, h1, Q, h2, rfl⟩ := h
    have r1 := cGo_runs h1
    have d := rbp_cx r1 (hgr _ _ _ _ h2) r1.ne_nil (cover1_facts (hg _ _ _ _ h2)).1
    exact d.mono (by decide) (by decide) (by decide) (by decide)
  | zoom c r =>
    unfold sRun at h
    rcases orElse_some h with h | h <;> exact sZoomBit_runs hz hzr h
  | lsplit c r a b =>
    unfold sRun at h
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨P1, h1, P2, h2, P3, h3, rfl⟩ := h
    have r1 := cGo_runs h1
    have r2 := cGo_runs h2
    have a := rbp_cx r2 (hgr _ _ _ _ h3) r2.ne_nil (cover1_facts (hg _ _ _ _ h3)).1
    have d := rbp_cx r1 a r1.ne_nil (append_ne_nil r2.ne_nil)
    simpa only [List.append_assoc] using d.mono (by decide) (by decide) (by decide) (by decide)
  | uturn c =>
    simp only [sValid] at hv
    unfold sRun at h
    rcases orElse_some h with h | h <;> exact sUturnBit_runs hv.2.1 h

theorem sCan_runs (hg : GoodS go) (hz : GoodZ goZ) (hgr : GoodSR go) (hzr : GoodZR goZ)
    {U V : ℕ} {pi x : Cell} {P : List Cell} (h : sCan go goZ U V pi x = some P) :
    RBP 10 16 11 5 P := by
  unfold sCan at h
  split_ifs at h with hl
  · have hU9 : (boxO U V).w ≤ 9 := by unfold sLeaf at hl; simp only [boxO]; omega
    have hV9 : (boxO U V).h ≤ 9 := by unfold sLeaf at hl; simp only [boxO]; omega
    exact (rb_of_run (leafG_run_turns hU9 hV9 h).1).mono (by decide) (by decide) (by decide) (by decide)
  · split at h
    · rename_i s hs
      have hv := List.find?_some hs
      simp only [sValidO, decide_eq_true_eq, Bool.false_eq_true, ↓reduceIte] at hv
      exact sRun_runs hg hz hgr hzr hv h
    · rename_i s hs
      have hv := List.find?_some hs
      simp only [sValidO, decide_eq_true_eq, ↓reduceIte] at hv
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨Q, hQ, rfl⟩ := h
      exact rbp_transpose (sRun_runs hg hz hgr hzr hv hQ)
    · cases h

theorem sStep_runs (hg : GoodS go) (hz : GoodZ goZ) (hgr : GoodSR go) (hzr : GoodZR goZ)
    {B : Box} {pi x : Cell} {P : List Cell} (h : sStep go goZ B pi x = some P) :
    RBP 10 16 11 5 P := by
  unfold sStep at h
  by_cases hx : B.mem x
  · simp only [hx, not_true_eq_false, ↓reduceIte] at h
    by_cases hinv : Inv1 B pi x
    · simp only [hinv, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact (rbp_of_runInv (stPath_runs hinv)).mono (by decide) (by decide) (by decide) (by decide)
    · simp only [hinv, ↓reduceIte] at h
      split at h
      · cases h
      · rename_i k hk
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨Q, hQ, rfl⟩ := h
        obtain ⟨-, -, hm⟩ := cover1_facts (sCan_sound hg hz hQ)
        exact rbp_fto (sCan_runs hg hz hgr hzr hQ) (fun p hp => by simpa [fU, fV] using hm p hp)
  · simp only [hx, not_false_eq_true, ↓reduceIte] at h
    cases h

theorem zRun_runs (hz : GoodZ goZ) (hgr : GoodSR go) (hzr : GoodZR goZ)
    {U V : ℕ} {pi x E1 E2 : Cell} {s : ZStep} {z : ZRes}
    (h : zRun go goZ U V pi x E1 E2 s = some z) :
    RBP 10 11 5 4 z.1 ∧ RBP 10 16 11 5 z.2.1 := by
  cases s with
  | hsplit r =>
    unfold zRun at h
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨A, hA, P, hP, rfl⟩ := h
    exact ⟨(rbp_of_runInv (cGo_runs hA)).mono (by decide) (by decide) (by decide) (by decide),
      hgr _ _ _ _ hP⟩
  | vsplit c =>
    unfold zRun at h
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨A, hA, P, hP, rfl⟩ := h
    exact ⟨(rbp_of_runInv (cGo_runs hA)).mono (by decide) (by decide) (by decide) (by decide),
      hgr _ _ _ _ hP⟩
  | zoom c r =>
    unfold zRun at h
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨PR, hPR, PT, hPT, z', hz', rfl⟩ := h
    have rR := cGo_runs hPR
    have rT := cGo_runs hPT
    obtain ⟨r1, r2⟩ := hzr _ _ _ _ _ _ hz'
    obtain ⟨n1, n2, -⟩ := zcover_facts (hz _ _ _ _ _ _ hz')
    split_ifs
    · exact ⟨(rbp_xc r1 rT.reverse n1 (reverse_ne_nil rT.ne_nil)).mono (by omega) (by omega)
        (by omega) (by omega),
        (rbp_cx rR.reverse r2 (reverse_ne_nil rR.ne_nil) n2).mono (by omega) (by omega) (by omega)
        (by omega)⟩
    · exact ⟨(rbp_xc r1 rR n1 rR.ne_nil).mono (by decide) (by decide) (by decide) (by decide),
        (rbp_cx rT r2 rT.ne_nil n2).mono (by decide) (by decide) (by decide) (by decide)⟩
  | vpeel c =>
    unfold zRun at h
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨PR, hPR, z', hz', rfl⟩ := h
    have rR := cGo_runs hPR
    obtain ⟨r1, r2⟩ := hzr _ _ _ _ _ _ hz'
    obtain ⟨n1, n2, -⟩ := zcover_facts (hz _ _ _ _ _ _ hz')
    split_ifs
    · exact ⟨r1, (rbp_cx rR.reverse r2 (reverse_ne_nil rR.ne_nil) n2).mono (by omega) (by omega)
        (by omega) (by omega)⟩
    · exact ⟨(rbp_xc r1 rR n1 rR.ne_nil).mono (by decide) (by decide) (by decide) (by decide), r2⟩
  | hpeel r =>
    unfold zRun at h
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨PT, hPT, z', hz', rfl⟩ := h
    have rT := cGo_runs hPT
    obtain ⟨r1, r2⟩ := hzr _ _ _ _ _ _ hz'
    obtain ⟨n1, n2, -⟩ := zcover_facts (hz _ _ _ _ _ _ hz')
    split_ifs
    · exact ⟨(rbp_xc r1 rT.reverse n1 (reverse_ne_nil rT.ne_nil)).mono (by omega) (by omega)
        (by omega) (by omega), r2⟩
    · exact ⟨r1, (rbp_cx rT r2 rT.ne_nil n2).mono (by decide) (by decide) (by decide) (by decide)⟩

theorem zCan_runs (hz : GoodZ goZ) (hgr : GoodSR go) (hzr : GoodZR goZ)
    {U V : ℕ} {pi x E1 E2 : Cell} {z : ZRes} (h : zCan go goZ U V pi x E1 E2 = some z) :
    RBP 10 11 5 4 z.1 ∧ RBP 10 16 11 5 z.2.1 := by
  unfold zCan at h
  split_ifs at h with hl
  · obtain ⟨r1, r2⟩ := rbp_leafZ hl h
    exact ⟨r1.mono (by omega) (by omega) (by omega) (le_refl _),
      r2.mono (by decide) (by decide) (by decide) (by decide)⟩
  · split at h
    · exact zRun_runs hz hgr hzr h
    · cases h

theorem zStep_runs (hg : GoodS go) (hz : GoodZ goZ) (hgr : GoodSR go) (hzr : GoodZR goZ)
    {Q : Box} {pi x e1 e2 : Cell} {z : ZRes} (h : zStep go goZ Q pi x e1 e2 = some z) :
    RBP 10 11 5 4 z.1 ∧ RBP 10 16 11 5 z.2.1 := by
  unfold zStep at h
  by_cases hm : Q.mem x ∧ Q.mem e1 ∧ Q.mem e2
  · simp only [hm, and_self, not_true_eq_false, ↓reduceIte] at h
    split at h
    · cases h
    · rename_i k hk
      split_ifs at h with ha hb
      · simp only [Option.map_eq_some_iff] at h
        obtain ⟨z', hz', rfl⟩ := h
        obtain ⟨r1, r2⟩ := zCan_runs hz hgr hzr hz'
        obtain ⟨-, -, -, -, m1, m2⟩ := zcover_facts (zCan_sound hg hz hz')
        exact ⟨rbp_fto r1 m1, rbp_fto r2 m2⟩
      · simp only [Option.map_eq_some_iff] at h
        obtain ⟨z', hz', rfl⟩ := h
        obtain ⟨r1, r2⟩ := zCan_runs hz hgr hzr hz'
        obtain ⟨-, -, -, -, m1, m2⟩ := zcover_facts (zCan_sound hg hz hz')
        exact ⟨rbp_fto r1 m1, rbp_fto r2 m2⟩
  · simp only [hm, not_false_eq_true, ↓reduceIte] at h
    cases h

end

theorem gen1_runs : ∀ n, GoodSR (sGo n) ∧ GoodZR (zGo n)
  | 0 => ⟨fun _ _ _ _ h => by simp [sGo] at h, fun _ _ _ _ _ _ h => by simp [zGo] at h⟩
  | n + 1 => by
    obtain ⟨hs, hz⟩ := gen1_sound n
    obtain ⟨hsr, hzr⟩ := gen1_runs n
    exact ⟨fun B pi x P h => sStep_runs hs hz hsr hzr (by simpa only [sGo] using h),
      fun Q pi x e1 e2 z h => zStep_runs hs hz hsr hzr (by simpa only [zGo] using h)⟩

/-- **Runs of the one-interior construction**: a path `onePath` returns has
first block at most 10 moves, every block at most 16 moves and last block
at most 11 moves. -/
theorem onePath_runs {B : Box} {pi x : Cell} {P : List Cell} (h : onePath B pi x = some P) :
    RBP 10 16 11 5 P :=
  (gen1_runs _).1 _ _ _ _ h

end StGilbert
