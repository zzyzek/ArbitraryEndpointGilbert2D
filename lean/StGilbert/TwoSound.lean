/-
SPDX-License-Identifier: CC0-1.0
Dedicated to the public domain under CC0 1.0 Universal.
-/
import StGilbert.Two

/-!
# Both ends interior: soundness of the W jobs

Every result of `wGo` is a cover of its box by two paths with the stated
ends (`WCover`). Table entries are checked by `coverB`; one-interior jobs
come from `onePath_sound`, corner jobs from `cGo_sound`; the parts are glued
with `glueStrip`, `gluePeel1`, `gluePeel2`, and child results are moved back
from their frames with `Cover.translate` and `Cover.frame`.
-/

namespace StGilbert.Two

/-- `z` is a cover of the canonical W job. -/
def WCover (U V : ℕ) (s t pa pb : Cell) (z : ZRes) : Prop :=
  Cover (boxO U V) (zJ z.2.2 s t pa pb) [z.1, z.2.1]

def GoodW (goW : Bool → ℕ → ℕ → Cell → Cell → Cell → Cell → Option ZRes) : Prop :=
  ∀ lp U V s t pa pb z, goW lp U V s t pa pb = some z → WCover U V s t pa pb z

/-! ## Helpers -/

theorem _root_.StGilbert.IsPathFT.rev {P : List Cell} {a b : Cell} (h : IsPathFT P a b) :
    IsPathFT P.reverse b a := by
  obtain ⟨hh, hl, hc⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · rw [List.head?_reverse]; exact hl
  · rw [List.getLast?_reverse]; exact hh
  · exact List.isChain_reverse.2 (hc.imp fun p q h => h.symm)

/-- Swapping the ends of a two-path cover: both paths reversed, in the other
order. -/
theorem _root_.StGilbert.Cover.swap2 {Q : Box} {a b x y : Cell} {P1 P2 : List Cell}
    (h : Cover Q [(a, x), (y, b)] [P1, P2]) :
    Cover Q [(b, y), (x, a)] [P2.reverse, P1.reverse] := by
  obtain ⟨h1, h2, h3⟩ := h
  have hP1 : IsPathFT P1 a x := (List.forall₂_cons.1 h1).1
  have hP2 : IsPathFT P2 y b := (List.forall₂_cons.1 (List.forall₂_cons.1 h1).2).1
  have hperm : [P2.reverse, P1.reverse].flatten.Perm [P1, P2].flatten := by
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
    exact ((List.reverse_perm P2).append (List.reverse_perm P1)).trans List.perm_append_comm
  refine ⟨List.Forall₂.cons hP2.rev (List.Forall₂.cons hP1.rev List.Forall₂.nil),
    hperm.nodup_iff.2 h2, fun p => ?_⟩
  rw [hperm.mem_iff]
  exact h3 p

theorem wChk_sound {U V : ℕ} {a b pa pb : Cell} {z z' : ZRes}
    (h : wChk U V a b pa pb z = some z') : WCover U V a b pa pb z' := by
  unfold wChk at h
  split_ifs at h with hc
  cases h
  exact coverB_sound hc

theorem wTab1_sound {lp : Bool} {U V : ℕ} {a b pa pb : Cell} {z : ZRes}
    (h : wTab1 lp U V a b pa pb = some z) : WCover U V a b pa pb z := by
  unfold wTab1 at h
  obtain ⟨e, -, he⟩ := Option.bind_eq_some_iff.1 h
  exact wChk_sound he

theorem wTabT_sound {lp : Bool} {U V : ℕ} {s t pa pb : Cell} {z : ZRes}
    (h : wTabT lp U V s t pa pb = some z) : WCover U V s t pa pb z := by
  unfold wTabT at h
  split_ifs at h
  · obtain ⟨z0, h0, rfl⟩ := Option.map_eq_some_iff.1 h
    have c := wTab1_sound h0
    unfold WCover at c ⊢
    cases hf : z0.2.2 <;> simp only [hf, zJ, Bool.not_false, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte] at c ⊢ <;> exact Cover.swap2 c
  · exact wTab1_sound h

/-! ## One-interior jobs -/

theorem oneJob_true {B : Box} {p e : Cell} {P : List Cell} (h : oneJob B p e true = some P) :
    Cover B [(e, p)] [P] := by
  unfold oneJob at h
  by_cases hc : Compat B p e
  · simp only [hc, ↓reduceIte, Option.map_eq_some_iff] at h
    obtain ⟨P0, h0, rfl⟩ := h
    exact (onePath_sound h0).reverse
  · simp [hc] at h

theorem oneJob_false {B : Box} {p e : Cell} {P : List Cell} (h : oneJob B p e false = some P) :
    Cover B [(p, e)] [P] := by
  unfold oneJob at h
  by_cases hc : Compat B p e
  · simp only [hc, ↓reduceIte, Option.map_eq_some_iff, Bool.false_eq_true] at h
    obtain ⟨P0, h0, rfl⟩ := h
    exact onePath_sound h0
  · simp [hc] at h

theorem pickC_fst {c a b k : ℕ} : (pickC (c, a) (c, b) k).1 = c := by
  unfold pickC; split_ifs <;> rfl

theorem pickC_snd {c a b k : ℕ} : (pickC (a, c) (b, c) k).2 = c := by
  unfold pickC; split_ifs <;> rfl

theorem pickC_mem {a b : Cell} {k : ℕ} : pickC a b k = a ∨ pickC a b k = b := by
  unfold pickC; split_ifs <;> simp

/-! ## Steps -/

section Sound
variable {goW : Bool → ℕ → ℕ → Cell → Cell → Cell → Cell → Option ZRes}

theorem wRun_sound (hg : GoodW goW) {lp : Bool} {U V : ℕ} {s t pa pb : Cell} {w : WStep}
    {z : ZRes} (hv : wValid lp U V s t w) (hgd : wGuard lp U V s t pa pb)
    (h : wRun goW lp U V s t pa pb w = some z) : WCover U V s t pa pb z := by
  obtain ⟨hs, ht, hpa, hpb⟩ := hgd
  simp only [boxO, Box.mem] at hs ht
  unfold WCover
  cases w with
  | sepx c =>
    simp only [wValid, ShapeOK] at hv
    simp only [wRun] at h
    split_ifs at h with hsc
    · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨P1, h1, P2, h2, rfl⟩ := h
      exact glueStrip (oneJob_true h1) (oneJob_false h2)
        (fun p => by simp only [boxO, Box.mem]; omega) (fun p => by simp only [Box.mem]; omega)
    · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨P1, h1, P2, h2, rfl⟩ := h
      exact glueStrip (oneJob_true h1) (oneJob_false h2)
        (fun p => by simp only [boxO, Box.mem]; omega) (fun p => by simp only [Box.mem]; omega)
  | sepy r =>
    simp only [wValid, ShapeOK] at hv
    simp only [wRun] at h
    split_ifs at h with hsr
    · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨P1, h1, P2, h2, rfl⟩ := h
      exact glueStrip (oneJob_true h1) (oneJob_false h2)
        (fun p => by simp only [boxO, Box.mem]; omega) (fun p => by simp only [Box.mem]; omega)
    · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨P1, h1, P2, h2, rfl⟩ := h
      exact glueStrip (oneJob_true h1) (oneJob_false h2)
        (fun p => by simp only [boxO, Box.mem]; omega) (fun p => by simp only [Box.mem]; omega)
  | peelx c =>
    simp only [wValid, ShapeOK] at hv
    obtain ⟨hst, ⟨_, _, _, _⟩, ⟨_, _, _, _⟩, -, -, -⟩ := hv
    simp only [wRun] at h
    split_ifs at h with hsc
    · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, wBack] at h
      obtain ⟨PR, hPR, ⟨z1, z2, f⟩, hz0, rfl⟩ := h
      have cR := cGo_sound hPR
      have cQ := (hg _ _ _ _ _ _ _ _ hz0).translate (c, 0)
      have hn1 : (pickC (c, V - 1) (c, V - 2) (col pb)).1 = c := pickC_fst
      rw [zJ_map] at cQ
      have e1 : tr (c, 0) (s.1 - c, s.2) = s := Prod.ext (by simp only [tr]; omega) (by simp [tr])
      have e2 : tr (c, 0) (t.1 - c, t.2) = t := Prod.ext (by simp only [tr]; omega) (by simp [tr])
      have e3 : tr (c, 0) (U - c - 1, pa.2) = pa := by
        rcases hpa with rfl | rfl <;> exact Prod.ext (by simp only [tr]; omega) (by simp [tr])
      have e4 : tr (c, 0) (0, (pickC (c, V - 1) (c, V - 2) (col pb)).2) =
          pickC (c, V - 1) (c, V - 2) (col pb) := Prod.ext (by simp only [tr]; omega) (by simp [tr])
      rw [e1, e2, e3, e4] at cQ
      have hp : ∀ p, (boxO U V).mem p ↔ (⟨c, 0, U - c, V⟩ : Box).mem p ∨ (⟨0, 0, c, V⟩ : Box).mem p :=
        fun p => by simp only [boxO, Box.mem]; omega
      have hd : ∀ p, (⟨c, 0, U - c, V⟩ : Box).mem p → ¬ (⟨0, 0, c, V⟩ : Box).mem p :=
        fun p => by simp only [Box.mem]; omega
      have hadj : Adj (pickC (c, V - 1) (c, V - 2) (col pb)) (c - 1, (pickC (c, V - 1) (c, V - 2) (col pb)).2) := by
        unfold Adj; omega
      cases f
      · simp only [zJ, Bool.false_eq_true, ↓reduceIte] at cQ ⊢
        exact gluePeel1 cQ cR hp hd hadj.symm
      · simp only [zJ, ↓reduceIte] at cQ ⊢
        exact gluePeel2 cQ cR hp hd hadj
    · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨PR, hPR, ⟨z1, z2, f⟩, hz0, rfl⟩ := h
      have cR := cGo_sound hPR
      have cQ := hg _ _ _ _ _ _ _ _ hz0
      unfold WCover at cQ
      have hn1 : (pickC (c - 1, 0) (c - 1, 1) (col pa)).1 = c - 1 := pickC_fst
      have hp : ∀ p, (boxO U V).mem p ↔ (boxO c V).mem p ∨ (⟨c, 0, U - c, V⟩ : Box).mem p :=
        fun p => by simp only [boxO, Box.mem]; omega
      have hd : ∀ p, (boxO c V).mem p → ¬ (⟨c, 0, U - c, V⟩ : Box).mem p :=
        fun p => by simp only [boxO, Box.mem]; omega
      have hadj : Adj (pickC (c - 1, 0) (c - 1, 1) (col pa)) (c, (pickC (c - 1, 0) (c - 1, 1) (col pa)).2) := by
        unfold Adj; omega
      cases f
      · simp only [zJ, Bool.false_eq_true, ↓reduceIte] at cQ ⊢
        exact gluePeel2 cQ cR hp hd hadj
      · simp only [zJ, ↓reduceIte] at cQ ⊢
        exact gluePeel1 cQ cR hp hd hadj.symm
  | peely r =>
    simp only [wValid, ShapeOK] at hv
    obtain ⟨hst, ⟨_, _, _, _⟩, ⟨_, _, _, _⟩, -, -, -⟩ := hv
    simp only [wRun] at h
    split_ifs at h with hsr
    · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, wBack] at h
      obtain ⟨PR, hPR, ⟨z1, z2, f⟩, hz0, rfl⟩ := h
      have cR := cGo_sound hPR
      have hn2 : (pickC (U - 1, r) (U - 2, r) (col pa)).2 = r := pickC_snd
      have hn1 : (pickC (U - 1, r) (U - 2, r) (col pa)).1 = U - 1 ∨
          (pickC (U - 1, r) (U - 2, r) (col pa)).1 = U - 2 := by
        rcases pickC_mem (a := (U - 1, r)) (b := (U - 2, r)) (k := col pa) with h1 | h1 <;>
          rw [h1] <;> simp
      have m1 : (⟨0, r, U, V - r⟩ : Box).mem s := by simp only [Box.mem]; omega
      have m2 : (⟨0, r, U, V - r⟩ : Box).mem t := by simp only [Box.mem]; omega
      have m3 : (⟨0, r, U, V - r⟩ : Box).mem pb := by
        simp only [Box.mem]
        rcases hpb with rfl | rfl
        · simp only; omega
        · unfold wB1; split_ifs <;> simp only <;> omega
      have m4 : (⟨0, r, U, V - r⟩ : Box).mem (pickC (U - 1, r) (U - 2, r) (col pa)) := by
        simp only [Box.mem]; omega
      have hp : ∀ p, (boxO U V).mem p ↔ (⟨0, r, U, V - r⟩ : Box).mem p ∨ (⟨0, 0, U, r⟩ : Box).mem p :=
        fun p => by simp only [boxO, Box.mem]; omega
      have hd : ∀ p, (⟨0, r, U, V - r⟩ : Box).mem p → ¬ (⟨0, 0, U, r⟩ : Box).mem p :=
        fun p => by simp only [Box.mem]; omega
      have hadj : Adj (pickC (U - 1, r) (U - 2, r) (col pa))
          ((pickC (U - 1, r) (U - 2, r) (col pa)).1, r - 1) := by
        unfold Adj; omega
      cases lp
      · simp only [Bool.not_false] at hz0 ⊢
        have cQ := Cover.frame (B := ⟨0, r, U, V - r⟩) (false, false) true (hg _ _ _ _ _ _ _ _ hz0)
        rw [zJ_map, fto_ffr m1, fto_ffr m2, fto_ffr m3, fto_ffr m4] at cQ
        cases f
        · simp only [zJ, Bool.false_eq_true, ↓reduceIte] at cQ ⊢
          exact gluePeel1 cQ cR hp hd hadj.symm
        · simp only [zJ, ↓reduceIte] at cQ ⊢
          exact gluePeel2 cQ cR hp hd hadj
      · simp only [Bool.not_true] at hz0 ⊢
        have cQ := Cover.frame (B := ⟨0, r, U, V - r⟩) (true, true) false (hg _ _ _ _ _ _ _ _ hz0)
        rw [zJ_map, fto_ffr m1, fto_ffr m2, fto_ffr m3, fto_ffr m4] at cQ
        cases f
        · simp only [zJ, Bool.false_eq_true, ↓reduceIte] at cQ ⊢
          exact gluePeel1 cQ cR hp hd hadj.symm
        · simp only [zJ, ↓reduceIte] at cQ ⊢
          exact gluePeel2 cQ cR hp hd hadj
    · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨PR, hPR, ⟨z1, z2, f⟩, hz0, rfl⟩ := h
      have cR := cGo_sound hPR
      have cQ := hg _ _ _ _ _ _ _ _ hz0
      unfold WCover at cQ
      have hn2 : (pickC (0, r - 1) (1, r - 1) (col pb)).2 = r - 1 := pickC_snd
      have hp : ∀ p, (boxO U V).mem p ↔ (boxO U r).mem p ∨ (⟨0, r, U, V - r⟩ : Box).mem p :=
        fun p => by simp only [boxO, Box.mem]; omega
      have hd : ∀ p, (boxO U r).mem p → ¬ (⟨0, r, U, V - r⟩ : Box).mem p :=
        fun p => by simp only [boxO, Box.mem]; omega
      have hadj : Adj (pickC (0, r - 1) (1, r - 1) (col pb)) ((pickC (0, r - 1) (1, r - 1) (col pb)).1, r) := by
        unfold Adj; omega
      cases f
      · simp only [zJ, Bool.false_eq_true, ↓reduceIte] at cQ ⊢
        exact gluePeel1 cQ cR hp hd hadj.symm
      · simp only [zJ, ↓reduceIte] at cQ ⊢
        exact gluePeel2 cQ cR hp hd hadj

theorem wCan_sound (hg : GoodW goW) {lp : Bool} {U V : ℕ} {s t pa pb : Cell} {z : ZRes}
    (h : wCan goW lp U V s t pa pb = some z) : WCover U V s t pa pb z := by
  unfold wCan at h
  by_cases hgd : wGuard lp U V s t pa pb
  · simp only [hgd, not_true_eq_false, ↓reduceIte] at h
    split at h
    · rename_i z0 heq
      split_ifs at heq
      cases h
      exact wTabT_sound heq
    · split_ifs at h
      split at h
      · rename_i w hw
        unfold wPlan at hw
        have hv := List.find?_some hw
        simp only [decide_eq_true_eq] at hv
        exact wRun_sound hg hv hgd h
      · exact absurd h (by simp)
  · simp [hgd] at h

end Sound

theorem wGo_sound : ∀ n, GoodW (wGo n)
  | 0 => fun _ _ _ _ _ _ _ _ h => by simp [wGo] at h
  | n + 1 => fun _ _ _ _ _ _ _ _ h => wCan_sound (wGo_sound n) h


end StGilbert.Two
