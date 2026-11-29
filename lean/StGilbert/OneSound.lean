/-
SPDX-License-Identifier: CC0-1.0
Dedicated to the public domain under CC0 1.0 Universal.
-/
import StGilbert.One

/-!
# One interior end: soundness

Every path returned by `onePath` is a Hamiltonian path of the box between
the given ends. Each rule glues covers of its parts: corner jobs are used
only under `Inv1` (`stPath_cover`), leaves only after `coverB`.
-/

namespace StGilbert

/-! ## Frames -/

theorem fto_mem {B : Box} {k : Bool × Bool} {sw : Bool} {q : Cell}
    (hq : (boxO (fU B sw) (fV B sw)).mem q) : B.mem (fto B k sw q) := by
  obtain ⟨k1, k2⟩ := k
  cases k1 <;> cases k2 <;> cases sw <;>
    simp only [fto, fU, fV, boxO, Box.mem, cond, ↓reduceIte, Bool.false_eq_true] at * <;> omega

theorem ffr_mem {B : Box} {k : Bool × Bool} {sw : Bool} {p : Cell} (hp : B.mem p) :
    (boxO (fU B sw) (fV B sw)).mem (ffr B k sw p) := by
  obtain ⟨k1, k2⟩ := k
  cases k1 <;> cases k2 <;> cases sw <;>
    simp only [ffr, fU, fV, boxO, Box.mem, cond, ↓reduceIte, Bool.false_eq_true] at * <;> omega

theorem fto_ffr {B : Box} {k : Bool × Bool} {sw : Bool} {p : Cell} (hp : B.mem p) :
    fto B k sw (ffr B k sw p) = p := by
  obtain ⟨k1, k2⟩ := k
  unfold Box.mem at hp
  cases k1 <;> cases k2 <;> cases sw <;>
    simp only [fto, ffr, cond, ↓reduceIte, Bool.false_eq_true] <;>
    exact Prod.ext (by simp only; omega) (by simp only; omega)

theorem fto_adj {B : Box} {k : Bool × Bool} {sw : Bool} {p q : Cell}
    (hp : (boxO (fU B sw) (fV B sw)).mem p) (hq : (boxO (fU B sw) (fV B sw)).mem q)
    (h : Adj p q) : Adj (fto B k sw p) (fto B k sw q) := by
  obtain ⟨k1, k2⟩ := k
  cases k1 <;> cases k2 <;> cases sw <;>
    simp only [fto, fU, fV, boxO, Box.mem, Adj, cond, ↓reduceIte, Bool.false_eq_true] at * <;>
    omega

theorem fto_inj {B : Box} {k : Bool × Bool} {sw : Bool} {p q : Cell}
    (hp : (boxO (fU B sw) (fV B sw)).mem p) (hq : (boxO (fU B sw) (fV B sw)).mem q)
    (h : fto B k sw p = fto B k sw q) : p = q := by
  obtain ⟨k1, k2⟩ := k
  cases k1 <;> cases k2 <;> cases sw <;>
    simp only [fto, fU, fV, boxO, Box.mem, Prod.mk.injEq, cond, ↓reduceIte,
      Bool.false_eq_true] at * <;>
    exact Prod.ext (by omega) (by omega)

/-- A cover of the canonical copy gives a cover of the box. -/
theorem Cover.frame {B : Box} (k : Bool × Bool) (sw : Bool) {J : List (Cell × Cell)}
    {S : List (List Cell)} (h : Cover (boxO (fU B sw) (fV B sw)) J S) :
    Cover B (J.map (fun e => (fto B k sw e.1, fto B k sw e.2))) (S.map (List.map (fto B k sw))) := by
  refine h.map (fto B k sw) (fun p q hp hq hpq => fto_adj hp hq hpq)
    (fun p q hp hq hpq => fto_inj hp hq hpq) ?_
  intro q
  constructor
  · intro hq; exact ⟨ffr B k sw q, ffr_mem hq, fto_ffr hq⟩
  · rintro ⟨p, hp, rfl⟩; exact fto_mem hp

/-! ## Results and helpers -/

/-- The two paths of `z` cover `Q`; the flag says which port each uses. -/
def ZCover (Q : Box) (pi x e1 e2 : Cell) (z : ZRes) : Prop :=
  Cover Q (zJ z.2.2 pi x e1 e2) [z.1, z.2.1]

def GoodS (go : Box → Cell → Cell → Option (List Cell)) : Prop :=
  ∀ B pi x P, go B pi x = some P → Cover B [(pi, x)] [P]

def GoodZ (goZ : Box → Cell → Cell → Cell → Cell → Option ZRes) : Prop :=
  ∀ Q pi x e1 e2 z, goZ Q pi x e1 e2 = some z → ZCover Q pi x e1 e2 z

theorem cGo_sound {B : Box} {a b : Cell} {P : List Cell} (h : cGo B a b = some P) :
    Cover B [(a, b)] [P] := by
  unfold cGo at h
  split_ifs at h with hi
  cases h
  exact stPath_cover hi

theorem zLeafT_sound {opp : Bool} {w h : ℕ} {pi x p1 p2 : Cell} {z : ZRes}
    (hz : zLeafT opp w h pi x p1 p2 = some z) : ZCover (boxO w h) pi x p1 p2 z := by
  unfold zLeafT at hz
  simp only [Option.bind_eq_some_iff] at hz
  obtain ⟨e, -, he⟩ := hz
  unfold ZCover
  split_ifs at he <;> (try cases he) <;> exact coverB_sound ‹_›

theorem pickC_eq (a b : Cell) (k : ℕ) : pickC a b k = a ∨ pickC a b k = b := by
  unfold pickC; split_ifs <;> simp

/-- The cell left of a picked cell of a column. -/
theorem adj_pickC_left {u v1 v2 k : ℕ} (hu : 1 ≤ u) :
    Adj (u - 1, (pickC (u, v1) (u, v2) k).2) (pickC (u, v1) (u, v2) k) := by
  unfold pickC; split_ifs <;> simp [Adj] <;> omega

/-- The cell below a picked cell of a row. -/
theorem adj_pickC_down {u1 u2 v k : ℕ} (hv : 1 ≤ v) :
    Adj (pickC (u1, v) (u2, v) k) ((pickC (u1, v) (u2, v) k).1, v - 1) := by
  unfold pickC; split_ifs <;> simp [Adj] <;> omega

/-- The cell right of a picked cell of a column. -/
theorem adj_pickC_right {u v1 v2 k : ℕ} :
    Adj (pickC (u, v1) (u, v2) k) (u + 1, (pickC (u, v1) (u, v2) k).2) := by
  unfold pickC; split_ifs <;> simp [Adj]

/-- The cell above a picked cell of a row. -/
theorem adj_pickC_up {u1 u2 v k : ℕ} :
    Adj (pickC (u1, v) (u2, v) k) ((pickC (u1, v) (u2, v) k).1, v + 1) := by
  unfold pickC; split_ifs <;> simp [Adj]

/-- The cell right of a picked cell of the column `u - 1`. -/
theorem adj_pickC_right' {u v1 v2 k : ℕ} (hu : 1 ≤ u) :
    Adj (pickC (u - 1, v1) (u - 1, v2) k) (u, (pickC (u - 1, v1) (u - 1, v2) k).2) := by
  unfold pickC; split_ifs <;> simp [Adj] <;> omega

/-- The cell above a picked cell of the row `v - 1`. -/
theorem adj_pickC_up' {u1 u2 v k : ℕ} (hv : 1 ≤ v) :
    Adj (pickC (u1, v - 1) (u2, v - 1) k) ((pickC (u1, v - 1) (u2, v - 1) k).1, v) := by
  unfold pickC; split_ifs <;> simp [Adj] <;> omega

theorem adj_left {u v : ℕ} (hu : 1 ≤ u) : Adj (u - 1, v) (u, v) := by
  unfold Adj; dsimp only; omega

theorem zJ_map (f : Cell → Cell) (t : Bool) (pi x p1 p2 : Cell) :
    (zJ t pi x p1 p2).map (fun e => (f e.1, f e.2)) = zJ t (f pi) (f x) (f p1) (f p2) := by
  cases t <;> rfl

theorem zJ_swap (t : Bool) (pi x p1 p2 : Cell) : zJ t pi x p2 p1 = zJ (!t) pi x p1 p2 := by
  cases t <;> rfl

theorem nearK_spec {B : Box} {p : Cell} {k : Bool × Bool} (h : nearK B p = some k) :
    NearC B k p := by
  unfold nearK at h
  have := List.find?_some h
  simpa using this

/-! ## S rules -/

section
variable {go : Box → Cell → Cell → Option (List Cell)}
  {goZ : Box → Cell → Cell → Cell → Cell → Option ZRes}

theorem sZoomBit_sound (hz : GoodZ goZ) {U V : ℕ} {pi x : Cell} {c r a : ℕ} {P : List Cell}
    (hc : 1 ≤ c) (hcU : c ≤ U) (hr : 1 ≤ r) (hrV : r ≤ V)
    (h : sZoomBit goZ U V pi x c r a = some P) : Cover (boxO U V) [(pi, x)] [P] := by
  unfold sZoomBit at h
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨PR, hPR, PT, hPT, z, hzz, rfl⟩ := h
  have cR := cGo_sound hPR
  have cT := cGo_sound hPT
  have cQ := hz _ _ _ _ _ _ hzz
  unfold ZCover zJ at cQ
  have hp1 : ∀ p, (⟨0, 0, c, V⟩ : Box).mem p ↔ (⟨0, 0, c, r⟩ : Box).mem p ∨ (⟨0, r, c, V - r⟩ : Box).mem p :=
    fun p => by simp only [Box.mem]; omega
  have hd1 : ∀ p, (⟨0, 0, c, r⟩ : Box).mem p → ¬ (⟨0, r, c, V - r⟩ : Box).mem p :=
    fun p => by simp only [Box.mem]; omega
  have hp2 : ∀ p, (boxO U V).mem p ↔ (⟨0, 0, c, V⟩ : Box).mem p ∨ (⟨c, 0, U - c, V⟩ : Box).mem p :=
    fun p => by simp only [boxO, Box.mem]; omega
  have hd2 : ∀ p, (⟨0, 0, c, V⟩ : Box).mem p → ¬ (⟨c, 0, U - c, V⟩ : Box).mem p :=
    fun p => by simp only [Box.mem]; omega
  cases hzt : z.2.2
  · simp only [hzt, Bool.false_eq_true, ↓reduceIte] at cQ ⊢
    have cL := gluePeel1 cQ cT hp1 hd1 (adj_pickC_down hr)
    have := glue3 cL cR hp2 hd2 (adj_pickC_left hc) (adj_pickC_left hc).symm
    simpa only [List.append_assoc] using this
  · simp only [hzt, ↓reduceIte] at cQ ⊢
    have cL := gluePeel2 cQ cT hp1 hd1 (adj_pickC_down hr).symm
    exact glue3 cL cR.reverse hp2 hd2 (adj_pickC_left hc) (adj_pickC_left hc).symm
theorem sUturnBit_sound {U V : ℕ} {pi x : Cell} {c a : ℕ} {P : List Cell}
    (hc : 1 ≤ c) (hcU : c ≤ U) (h : sUturnBit U V pi x c a = some P) :
    Cover (boxO U V) [(pi, x)] [P] := by
  unfold sUturnBit at h
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨PR, hPR, z, hzz, rfl⟩ := h
  have cR := cGo_sound hPR
  have cL := zLeafT_sound hzz
  unfold ZCover zJ boxO at cL
  have hp : ∀ p, (boxO U V).mem p ↔ (⟨0, 0, c, V⟩ : Box).mem p ∨ (⟨c, 0, U - c, V⟩ : Box).mem p :=
    fun p => by simp only [boxO, Box.mem]; omega
  have hd : ∀ p, (⟨0, 0, c, V⟩ : Box).mem p → ¬ (⟨c, 0, U - c, V⟩ : Box).mem p :=
    fun p => by simp only [Box.mem]; omega
  cases hzt : z.2.2
  · simp only [hzt, Bool.false_eq_true, ↓reduceIte] at cL ⊢
    exact glue3 cL cR hp hd (adj_pickC_left hc) (adj_pickC_left hc).symm
  · simp only [hzt, ↓reduceIte] at cL ⊢
    exact glue3 cL cR.reverse hp hd (adj_pickC_left hc) (adj_pickC_left hc).symm

theorem sRun_sound (hg : GoodS go) (hz : GoodZ goZ) {U V : ℕ} {pi x : Cell} {s : SStep}
    {P : List Cell} (hv : sValid U V pi x s) (h : sRun go goZ U V pi x s = some P) :
    Cover (boxO U V) [(pi, x)] [P] := by
  cases s with
  | sep c j =>
    simp only [sValid, ShapeOK] at hv
    unfold sRun at h
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨P1, h1, Q, h2, rfl⟩ := h
    exact glue2 (cGo_sound h1) (hg _ _ _ _ h2)
      (fun p => by simp only [boxO, Box.mem]; omega) (fun p => by simp only [Box.mem]; omega)
      (adj_left (by omega))
  | zoom c r =>
    simp only [sValid, ShapeOK] at hv
    unfold sRun at h
    rcases orElse_some h with h | h <;> exact sZoomBit_sound hz (by omega) (by omega) (by omega) (by omega) h
  | lsplit c r a b =>
    simp only [sValid, ShapeOK] at hv
    unfold sRun at h
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨P1, h1, P2, h2, P3, h3, rfl⟩ := h
    have cL := glueStrip (cGo_sound h1) (hg _ _ _ _ h3) (S := ⟨0, 0, c, V⟩)
      (fun p => by simp only [Box.mem]; omega) (fun p => by simp only [Box.mem]; omega)
    exact glue3 cL (cGo_sound h2) (fun p => by simp only [boxO, Box.mem]; omega)
      (fun p => by simp only [Box.mem]; omega) (adj_left (by omega)) (adj_left (by omega)).symm
  | uturn c =>
    simp only [sValid, ShapeOK] at hv
    unfold sRun at h
    rcases orElse_some h with h | h <;> exact sUturnBit_sound (by omega) (by omega) h

theorem sCan_sound (hg : GoodS go) (hz : GoodZ goZ) {U V : ℕ} {pi x : Cell} {P : List Cell}
    (h : sCan go goZ U V pi x = some P) : Cover (boxO U V) [(pi, x)] [P] := by
  unfold sCan at h
  split_ifs at h with hl
  · exact leafG_sound h
  · split at h
    · rename_i s hs
      have hv := List.find?_some hs
      simp only [sValidO, decide_eq_true_eq, Bool.false_eq_true, ↓reduceIte] at hv
      exact sRun_sound hg hz hv h
    · rename_i s hs
      have hv := List.find?_some hs
      simp only [sValidO, decide_eq_true_eq, ↓reduceIte] at hv
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨Q, hQ, rfl⟩ := h
      have := (sRun_sound hg hz hv hQ).transpose
      simpa [boxO, Box.T] using this
    · cases h

theorem sStep_sound (hg : GoodS go) (hz : GoodZ goZ) {B : Box} {pi x : Cell} {P : List Cell}
    (h : sStep go goZ B pi x = some P) : Cover B [(pi, x)] [P] := by
  unfold sStep at h
  by_cases hx : B.mem x
  · simp only [hx, not_true_eq_false, ↓reduceIte] at h
    by_cases hinv : Inv1 B pi x
    · simp only [hinv, ↓reduceIte, Option.some.injEq] at h
      subst h; exact stPath_cover hinv
    · simp only [hinv, ↓reduceIte] at h
      split at h
      · cases h
      · rename_i k hk
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨Q, hQ, rfl⟩ := h
        have hpi := (nearK_spec hk).1
        have := Cover.frame (B := B) k false (sCan_sound hg hz hQ)
        simpa [fto_ffr hpi, fto_ffr hx] using this
  · simp only [hx, not_false_eq_true, ↓reduceIte] at h
    cases h

/-! ## Z rules -/

theorem zRun_sound (hg : GoodS go) (hz : GoodZ goZ) {U V : ℕ} {pi x E1 E2 : Cell} {s : ZStep}
    {z : ZRes} (hv : zValid U V x s) (h : zRun go goZ U V pi x E1 E2 s = some z) :
    ZCover (boxO U V) pi x E1 E2 z := by
  unfold ZCover zJ
  cases s with
  | hsplit r =>
    simp only [zValid, ShapeOK] at hv
    unfold zRun at h
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨A, hA, P, hP, rfl⟩ := h
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact glueStrip (cGo_sound hA) (hg _ _ _ _ hP)
      (fun p => by simp only [boxO, Box.mem]; omega) (fun p => by simp only [Box.mem]; omega)
  | vsplit c =>
    simp only [zValid, ShapeOK] at hv
    unfold zRun at h
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨A, hA, P, hP, rfl⟩ := h
    simp only [↓reduceIte]
    exact glueStrip (cGo_sound hA) (hg _ _ _ _ hP)
      (fun p => by simp only [boxO, Box.mem]; omega) (fun p => by simp only [Box.mem]; omega)
  | zoom c r =>
    simp only [zValid, ShapeOK] at hv
    unfold zRun at h
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨PR, hPR, PT, hPT, z', hz', rfl⟩ := h
    have cR := cGo_sound hPR
    have cT := cGo_sound hPT
    have cQ := hz _ _ _ _ _ _ hz'
    unfold ZCover zJ at cQ
    have hp1 : ∀ p, (⟨0, 0, c, V⟩ : Box).mem p ↔ (⟨0, 0, c, r⟩ : Box).mem p ∨ (⟨0, r, c, V - r⟩ : Box).mem p :=
      fun p => by simp only [Box.mem]; omega
    have hd1 : ∀ p, (⟨0, 0, c, r⟩ : Box).mem p → ¬ (⟨0, r, c, V - r⟩ : Box).mem p :=
      fun p => by simp only [Box.mem]; omega
    have hp2 : ∀ p, (boxO U V).mem p ↔ (⟨0, 0, c, V⟩ : Box).mem p ∨ (⟨c, 0, U - c, V⟩ : Box).mem p :=
      fun p => by simp only [boxO, Box.mem]; omega
    have hd2 : ∀ p, (⟨0, 0, c, V⟩ : Box).mem p → ¬ (⟨c, 0, U - c, V⟩ : Box).mem p :=
      fun p => by simp only [Box.mem]; omega
    cases hzt : z'.2.2
    · simp only [hzt, Bool.false_eq_true, ↓reduceIte] at cQ ⊢
      have cL := gluePeel1 cQ cT hp1 hd1 (adj_pickC_up' (by omega)).symm
      have := gluePeel2 cL cR.reverse hp2 hd2 (adj_pickC_right' (by omega))
      simpa only [List.reverse_reverse] using this
    · simp only [hzt, ↓reduceIte] at cQ ⊢
      have cL := gluePeel2 cQ cT hp1 hd1 (adj_pickC_up' (by omega))
      exact gluePeel1 cL cR.reverse hp2 hd2 (adj_pickC_right' (by omega)).symm
  | vpeel c =>
    simp only [zValid, ShapeOK] at hv
    unfold zRun at h
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨PR, hPR, z', hz', rfl⟩ := h
    have cR := cGo_sound hPR
    have cQ := hz _ _ _ _ _ _ hz'
    unfold ZCover zJ at cQ
    have hp2 : ∀ p, (boxO U V).mem p ↔ (⟨0, 0, c, V⟩ : Box).mem p ∨ (⟨c, 0, U - c, V⟩ : Box).mem p :=
      fun p => by simp only [boxO, Box.mem]; omega
    have hd2 : ∀ p, (⟨0, 0, c, V⟩ : Box).mem p → ¬ (⟨c, 0, U - c, V⟩ : Box).mem p :=
      fun p => by simp only [Box.mem]; omega
    cases hzt : z'.2.2
    · simp only [hzt, Bool.false_eq_true, ↓reduceIte] at cQ ⊢
      have := gluePeel2 cQ cR.reverse hp2 hd2 (adj_pickC_right' (by omega))
      simpa only [List.reverse_reverse] using this
    · simp only [hzt, ↓reduceIte] at cQ ⊢
      exact gluePeel1 cQ cR.reverse hp2 hd2 (adj_pickC_right' (by omega)).symm
  | hpeel r =>
    simp only [zValid, ShapeOK] at hv
    unfold zRun at h
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨PT, hPT, z', hz', rfl⟩ := h
    have cT := cGo_sound hPT
    have cQ := hz _ _ _ _ _ _ hz'
    unfold ZCover zJ at cQ
    have hp2 : ∀ p, (boxO U V).mem p ↔ (⟨0, 0, U, r⟩ : Box).mem p ∨ (⟨0, r, U, V - r⟩ : Box).mem p :=
      fun p => by simp only [boxO, Box.mem]; omega
    have hd2 : ∀ p, (⟨0, 0, U, r⟩ : Box).mem p → ¬ (⟨0, r, U, V - r⟩ : Box).mem p :=
      fun p => by simp only [Box.mem]; omega
    cases hzt : z'.2.2
    · simp only [hzt, Bool.false_eq_true, ↓reduceIte] at cQ ⊢
      exact gluePeel1 cQ cT hp2 hd2 (adj_pickC_up' (by omega)).symm
    · simp only [hzt, ↓reduceIte] at cQ ⊢
      exact gluePeel2 cQ cT hp2 hd2 (adj_pickC_up' (by omega))

theorem zCan_sound (hg : GoodS go) (hz : GoodZ goZ) {U V : ℕ} {pi x E1 E2 : Cell} {z : ZRes}
    (h : zCan go goZ U V pi x E1 E2 = some z) : ZCover (boxO U V) pi x E1 E2 z := by
  unfold zCan at h
  split_ifs at h with hl
  · exact zLeafT_sound h
  · split at h
    · rename_i s hs
      have hv := List.find?_some hs
      simp only [decide_eq_true_eq] at hv
      exact zRun_sound hg hz hv h
    · cases h

theorem zStep_sound (hg : GoodS go) (hz : GoodZ goZ) {Q : Box} {pi x e1 e2 : Cell} {z : ZRes}
    (h : zStep go goZ Q pi x e1 e2 = some z) : ZCover Q pi x e1 e2 z := by
  unfold zStep at h
  by_cases hm : Q.mem x ∧ Q.mem e1 ∧ Q.mem e2
  · simp only [hm, and_self, not_true_eq_false, ↓reduceIte] at h
    obtain ⟨hx, h1, h2⟩ := hm
    split at h
    · cases h
    · rename_i k hk
      have hpi := (nearK_spec hk).1
      split_ifs at h with ha hb
      · simp only [Option.map_eq_some_iff] at h
        obtain ⟨z', hz', rfl⟩ := h
        have := Cover.frame (B := Q) k (decide (Q.w < Q.h)) (zCan_sound hg hz hz')
        unfold ZCover
        rw [zJ_map] at this
        simpa [fto_ffr hpi, fto_ffr hx, fto_ffr h1, fto_ffr h2] using this
      · simp only [Option.map_eq_some_iff] at h
        obtain ⟨z', hz', rfl⟩ := h
        have := Cover.frame (B := Q) k (decide (Q.w < Q.h)) (zCan_sound hg hz hz')
        unfold ZCover
        rw [zJ_map, zJ_swap] at this
        simpa [fto_ffr hpi, fto_ffr hx, fto_ffr h1, fto_ffr h2] using this
  · simp only [hm, not_false_eq_true, ↓reduceIte] at h
    cases h

end

/-! ## The construction -/

theorem gen1_sound : ∀ n, GoodS (sGo n) ∧ GoodZ (zGo n)
  | 0 => ⟨fun _ _ _ _ h => by simp [sGo] at h, fun _ _ _ _ _ _ h => by simp [zGo] at h⟩
  | n + 1 => by
    obtain ⟨hs, hz⟩ := gen1_sound n
    exact ⟨fun B pi x P h => sStep_sound hs hz (by simpa only [sGo] using h),
      fun Q pi x e1 e2 z h => zStep_sound hs hz (by simpa only [zGo] using h)⟩

/-- Soundness: a returned path is a Hamiltonian path of the box from `π` to
`x`. -/
theorem onePath_sound {B : Box} {pi x : Cell} {P : List Cell} (h : onePath B pi x = some P) :
    Cover B [(pi, x)] [P] :=
  (gen1_sound _).1 _ _ _ _ h

end StGilbert
