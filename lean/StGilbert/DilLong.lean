/-
SPDX-License-Identifier: CC0-1.0
Dedicated to the public domain under CC0 1.0 Universal.
-/
import StGilbert.DilDens
import StGilbert.LongComplete

/-!
# Dilation of long-box paths: pieces are dense (Euclidean)

Every path the long-box rules build is a chain of dense blocks (`FatD m 45`):
its pieces are corner (`SegB 32`, `PreB 15`, `SufB 15`), one-interior
(`SegB 44`), and two-path (`SegB 45`, `SufB 28`, `PreB 28`) jobs. Merging a
two-path piece into a corner block across one junction costs `28 + 15 + 2 = 45`.

Fractions:
* rings in a box of short side `U` need `28 m + 12 ≤ U` (`1 ≤ m`);
* one-interior jobs `lsGo` need `56 m + 26 ≤ U` (`1 ≤ m`);
* long boxes `longPath` need `60 m + 18 ≤ u` (`2 ≤ m`), since any sub-box of
  height `H' ∈ [U / 3, U)` is `ShapeOK` and solved by a single `onePath` block
  (`lsGo_fat_wide`).
-/

namespace StGilbert.Long

open StGilbert.Two

theorem fU_lsw (B : Box) : fU B (lsw B) = min B.w B.h ∧ fV B (lsw B) = max B.w B.h := by
  unfold fU fV lsw
  by_cases h : B.h < B.w
  · simp only [h, decide_true, ↓reduceIte]; omega
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]; omega

/-- In the frame of a long corner job, the far end is next to the far short
side. -/
def Opp (B : Box) (a b : Cell) : Prop :=
  ∀ k, nearK B a = some k → fV B (lsw B) ≤ (ffr B k (lsw B) b).2 + 2

theorem near_bot {B : Box} {k : Bool × Bool} {a : Cell} (h : NearC B k a) (ha : a.2 + 2 < B.y0 + B.h) :
    k.2 = false := by
  obtain ⟨-, hd⟩ := h
  obtain ⟨k1, k2⟩ := k
  cases k2
  · rfl
  · simp only [Bool.cond_true] at hd; omega

theorem near_top {B : Box} {k : Bool × Bool} {a : Cell} (h : NearC B k a) (ha : B.y0 + 1 < a.2) :
    k.2 = true := by
  obtain ⟨-, hd⟩ := h
  obtain ⟨k1, k2⟩ := k
  cases k2
  · simp only [Bool.cond_false] at hd; omega
  · rfl

/-- Opposite ends, start next to a bottom corner of an upright box. -/
theorem opp_bot {B : Box} {a b : Cell} (hsw : B.w ≤ B.h) (ha : a.2 + 2 < B.y0 + B.h)
    (hb : B.y0 + B.h ≤ b.2 + 2) (hby : B.y0 ≤ b.2) : Opp B a b := by
  intro k hk
  have hk2 := near_bot (nearK_spec hk) ha
  have hl : lsw B = false := by simp [lsw]; omega
  rw [hl]
  obtain ⟨k1, k2⟩ := k
  simp only at hk2
  subst hk2
  simp only [fV, ffr, Bool.false_eq_true, ↓reduceIte, Bool.cond_false]
  omega

/-- Opposite ends, start next to a top corner of an upright box. -/
theorem opp_top {B : Box} {a b : Cell} (hsw : B.w ≤ B.h) (ha : B.y0 + 1 < a.2) (hb : b.2 ≤ B.y0 + 1)
    (hbm : b.2 < B.y0 + B.h) : Opp B a b := by
  intro k hk
  have hk2 := near_top (nearK_spec hk) ha
  have hl : lsw B = false := by simp [lsw]; omega
  rw [hl]
  obtain ⟨k1, k2⟩ := k
  simp only at hk2
  subst hk2
  simp only [fV, ffr, Bool.false_eq_true, ↓reduceIte, Bool.cond_true]
  omega

/-- Opposite ends: next to diagonally opposite corners. -/
theorem opp_diag {B : Box} {a b : Cell} {k : Bool × Bool} (hw : 4 ≤ B.w) (hh : 4 ≤ B.h)
    (ha : NearC B k a) (hb : NearC B (!k.1, !k.2) b) : Opp B a b := by
  intro k' hk'
  have e := nearC_unique hw hh (nearK_spec hk') ha
  subst e
  obtain ⟨x0, y0, w, h⟩ := B
  obtain ⟨b1, b2⟩ := b
  obtain ⟨k1, k2⟩ := k'
  obtain ⟨hmb, hbn⟩ := hb
  simp only [Box.mem] at hmb
  unfold lsw
  by_cases hs : h < w
  · simp only [hs, decide_true, fV, ffr, ↓reduceIte]
    cases k1 <;> cases k2 <;> simp only [cond, Bool.not_true, Bool.not_false] at hbn ⊢ <;> omega
  · simp only [hs, decide_false, fV, ffr, Bool.false_eq_true, ↓reduceIte]
    cases k1 <;> cases k2 <;> simp only [cond, Bool.not_true, Bool.not_false] at hbn ⊢ <;> omega

set_option maxHeartbeats 4000000 in
/-- The ends of a long corner job in its frame: `a` next to the origin, `b`
next to some corner. -/
theorem lcf_frame {B : Box} {a b : Cell} {k kb : Bool × Bool} (hka : NearC B k a) (hkb : NearC B kb b) :
    (ffr B k (lsw B) a).1 + (ffr B k (lsw B) a).2 ≤ 1 ∧
    min (ffr B k (lsw B) b).1 (fU B (lsw B) - 1 - (ffr B k (lsw B) b).1) +
      min (ffr B k (lsw B) b).2 (fV B (lsw B) - 1 - (ffr B k (lsw B) b).2) ≤ 1 := by
  obtain ⟨x0, y0, w, h⟩ := B
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  obtain ⟨k1, k2⟩ := k
  obtain ⟨c1, c2⟩ := kb
  obtain ⟨hma, hka⟩ := hka
  obtain ⟨hmb, hkb⟩ := hkb
  simp only [Box.mem] at hma hmb hka hkb
  by_cases hs : h < w
  · have hsw : lsw ⟨x0, y0, w, h⟩ = true := by simp [lsw, hs]
    rw [hsw]
    cases k1 <;> cases k2 <;> cases c1 <;> cases c2 <;>
      simp only [ffr, fU, fV, cond, ↓reduceIte] at hka hkb ⊢ <;> omega
  · have hsw : lsw ⟨x0, y0, w, h⟩ = false := by simp [lsw, hs]
    rw [hsw]
    cases k1 <;> cases k2 <;> cases c1 <;> cases c2 <;>
      simp only [ffr, fU, fV, cond, Bool.false_eq_true, ↓reduceIte] at hka hkb ⊢ <;> omega

/-- The claim for long corner jobs. -/
def FatLC (P : List Cell) (B : Box) (a b : Cell) : Prop :=
  ∀ m, (m ≤ 4 ∨ m + 1 ≤ min B.w B.h / 2 ∨ (Opp B a b ∧ m ≤ min B.w B.h)) → FatDE m 45 15 P

set_option maxHeartbeats 2000000 in
theorem lcCan_fat {n U V : ℕ} {a b : Cell} {Q : List Cell}
    (ih : ∀ B a b P, lcGo n B a b = some P → FatLC P B a b)
    (h : lcCan (lcGo n) U V a b = some Q) (hUV : U ≤ V) (hsh : 4 ≤ U → 3 * U < V)
    (ha : a.1 + a.2 ≤ 1) (hb : (boxO U V).mem b)
    (hbn : min b.1 (U - 1 - b.1) + min b.2 (V - 1 - b.2) ≤ 1)
    {m : ℕ} (hm : m ≤ 4 ∨ m + 1 ≤ U / 2 ∨ (V ≤ b.2 + 2 ∧ m ≤ U)) :
    FatDE m 45 15 Q := by
  simp only [boxO, Box.mem] at hb
  unfold lcCan at h
  by_cases hb2 : V ≤ b.2 + 2
  · simp only [hb2, ↓reduceIte, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨P1, h1, P2, h2, rfl⟩ := h
    generalize hmm : (if U % 2 = 1 then V / 2 - V / 2 % 2 else V / 2) = m' at h1 h2
    have hm' : V / 2 - 1 ≤ m' ∧ m' ≤ V / 2 := by rw [← hmm]; split_ifs <;> omega
    generalize (if b.1 ≤ 1 then 0 else U - 2) = jx at h1 h2
    generalize hj : pickC (jx, m' - 1) (jx + 1, m' - 1) (needC ⟨0, 0, U, m'⟩ a) = j at h1 h2
    have hj2 : j.2 = m' - 1 := by rw [← hj]; exact pickC_snd _ _ _ _
    by_cases h4 : m ≤ 4
    · exact (ih _ _ _ _ h1 m (Or.inl h4)).append
        (ih _ _ _ _ h2 m (Or.inl h4))
    have hU5 : 5 ≤ U := by omega
    have h3 := hsh (by omega)
    have hmU : m ≤ U := by omega
    refine (ih _ _ _ _ h1 m (Or.inr (Or.inr ⟨?_, by dsimp only; omega⟩))).append
      (ih _ _ _ _ h2 m (Or.inr (Or.inr ⟨?_, by dsimp only; omega⟩)))
    · exact opp_bot (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
        (by dsimp only; omega)
    · exact opp_bot (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
        (by dsimp only; omega)
  · simp only [hb2, ↓reduceIte, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨P1, h1, P2, h2, rfl⟩ := h
    generalize hcc : (if V % 2 = 1 then U / 2 - U / 2 % 2 else U / 2) = c at h1 h2
    have hc' : U / 2 - 1 ≤ c ∧ c ≤ U / 2 := by rw [← hcc]; split_ifs <;> omega
    generalize hj : pickC (c - 1, V - 1) (c - 1, V - 2) (needC ⟨0, 0, c, V⟩ a) = j at h1 h2
    have hj1 : j.1 = c - 1 := by rw [← hj]; exact pickC_fst _ _ _ _
    have hj2 : j.2 = V - 1 ∨ j.2 = V - 2 := by rw [← hj]; unfold pickC; split_ifs <;> simp
    by_cases h4 : m ≤ 4
    · exact (ih _ _ _ _ h1 m (Or.inl h4)).append
        (ih _ _ _ _ h2 m (Or.inl h4))
    have hmU : m + 1 ≤ U / 2 := by omega
    have h3 := hsh (by omega)
    refine (ih _ _ _ _ h1 m (Or.inr (Or.inr ⟨?_, by dsimp only; omega⟩))).append
      (ih _ _ _ _ h2 m (Or.inr (Or.inr ⟨?_, by dsimp only; omega⟩)))
    · exact opp_bot (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
        (by dsimp only; omega)
    · exact opp_top (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
        (by dsimp only; omega)

/-- **Long corner jobs are chains of fat blocks.** -/
theorem lcGo_fat : ∀ n (B : Box) (a b : Cell) (P : List Cell), lcGo n B a b = some P → FatLC P B a b := by
  intro n
  induction n with
  | zero => intro B a b P h; simp [lcGo] at h
  | succ n ih =>
    intro B a b P h m hm
    unfold lcGo at h
    split_ifs at h with h1 h2
    · simp only [Option.some.injEq] at h
      subst h
      obtain ⟨s1, s2, s3, s4⟩ := h1.1
      have hmm : m ≤ min B.w B.h := by omega
      exact FatDE.single (blkD_of_cover (stPath_cover h1) ((stPath_dil h1).segB.mono (by norm_num))
        (hmm.trans (min_le_left _ _)) (hmm.trans (min_le_right _ _))) (stPath_dil h1).preB
        (stPath_dil h1).sufB
    · split at h
      · next k k2 ha hb =>
        obtain ⟨Q, hQ, rfl⟩ := Option.map_eq_some_iff.1 h
        have cQ := lcCan_sound (lcGo_sound n) hQ
        obtain ⟨fa, fb⟩ := lcf_frame (nearK_spec ha) (nearK_spec hb)
        obtain ⟨eU, eV⟩ := fU_lsw B
        have hbm := ffr_mem (k := k) (sw := lsw B) (nearK_spec hb).1
        have hsh : 4 ≤ fU B (lsw B) → 3 * fU B (lsw B) < fV B (lsw B) := by
          intro h4; unfold ShapeOK at h2; rw [eU] at h4; rw [eU, eV]; omega
        have hm' : m ≤ 4 ∨ m + 1 ≤ fU B (lsw B) / 2 ∨
            (fV B (lsw B) ≤ (ffr B k (lsw B) b).2 + 2 ∧ m ≤ fU B (lsw B)) := by
          rw [eU]
          rcases hm with hm | hm | ⟨ho, hm⟩
          · exact Or.inl hm
          · exact Or.inr (Or.inl hm)
          · exact Or.inr (Or.inr ⟨ho k ha, hm⟩)
        have fQ := lcCan_fat (m := m) ih hQ (by rw [eU, eV]; omega) hsh fa hbm fb hm'
        exact fQ.map
          (fun x hx y hy => d1_fto ((cover1_facts cQ).2.2 x hx) ((cover1_facts cQ).2.2 y hy))
          (fun x hx y hy => d2sq_fto ((cover1_facts cQ).2.2 x hx) ((cover1_facts cQ).2.2 y hy))
      · simp at h

/-! ## Two-path boxes and rings -/

theorem wAt_dil {n : ℕ} {M : Box} {k : Bool × Bool} {sw lp : Bool} {s t pa pb : Cell} {z : ZRes}
    (h : wAt n M k sw lp s t pa pb = some z) :
    SegB 45 z.1 ∧ SegB 45 z.2.1 ∧ z.1 ≠ [] ∧ z.2.1 ≠ [] ∧ (∀ p ∈ z.1, M.mem p) ∧
      (∀ p ∈ z.2.1, M.mem p) ∧ SufB 28 z.1 ∧ PreB 28 z.2.1 := by
  have cM := wAt_sound h
  have hf : z.1 ≠ [] ∧ z.2.1 ≠ [] ∧ (∀ p ∈ z.1, M.mem p) ∧ (∀ p ∈ z.2.1, M.mem p) := by
    cases hz : z.2.2
    · rw [hz] at cM
      simp only [zJ, Bool.false_eq_true, ↓reduceIte] at cM
      obtain ⟨n1, n2, -, -, m1, m2⟩ := cover2_facts cM
      exact ⟨n1, n2, m1, m2⟩
    · rw [hz] at cM
      simp only [zJ, ↓reduceIte] at cM
      obtain ⟨n1, n2, -, -, m1, m2⟩ := cover2_facts cM
      exact ⟨n1, n2, m1, m2⟩
  obtain ⟨f1, f2, f3, f4⟩ := hf
  unfold wAt at h
  split_ifs at h with hg
  obtain ⟨z0, hz0, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨-, -, -, -, m1, m2⟩ := wcover_facts (wGo_sound n _ _ _ _ _ _ _ _ hz0)
  have hd := wGo_dil n _ _ _ _ _ _ _ _ hz0
  exact ⟨hd.1.2.map (fun x hx y hy => d2sq_fto (m1 x hx) (m1 y hy)),
    hd.2.2.map (fun x hx y hy => d2sq_fto (m2 x hx) (m2 y hy)), f1, f2, f3, f4,
    hd.1.1.map (fun x hx y hy => d2sq_fto (m1 x hx) (m1 y hy)),
    hd.2.1.map (fun x hx y hy => d2sq_fto (m2 x hx) (m2 y hy))⟩

/-- A ring: the two paths of the two-path box are merged into the first and
the last block of the outer path. -/
theorem ringJoin_fat {z : ZRes} {Q1 Q2 : List Cell} {c m DZ : ℕ} (f1 : FatDE c 45 15 Q1)
    (f2 : FatDE c 45 15 Q2) (n1 : Q1 ≠ []) (n2 : Q2 ≠ []) (s1 : SegB 45 z.1)
    (s2 : SegB 45 z.2.1) (t1 : SufB 28 z.1) (t2 : PreB 28 z.2.1) (e1 : z.1 ≠ []) (e2 : z.2.1 ≠ [])
    (d1z : ∀ x ∈ z.1, ∀ y ∈ z.1, d1 x y ≤ DZ) (d2z : ∀ x ∈ z.2.1, ∀ y ∈ z.2.1, d1 x y ≤ DZ)
    (hc : (ringJoin z (Q1 ++ Q2)).IsChain Adj) (hmz : m * (DZ + 1 + 2 * c) ≤ 2 * (c * c)) :
    FatD m 45 (ringJoin z (Q1 ++ Q2)) := by
  unfold ringJoin at hc ⊢
  split_ifs at hc ⊢
  · have e : z.1 ++ (Q1 ++ Q2).reverse ++ z.2.1 = (z.1 ++ Q2.reverse) ++ (Q1.reverse ++ z.2.1) := by
      simp
    rw [e] at hc ⊢
    have hl := FatD.merge_left (C' := 45) f2.reverse (by simpa using n2) e1 d1z s1 t1
      (chain_left hc) hmz le_rfl (by omega)
    have hr := FatD.merge_right (C' := 45) f1.reverse (by simpa using n1) e2 d2z s2 t2
      (chain_right hc) hmz le_rfl (by omega)
    exact hl.append hr
  · have e : z.1 ++ (Q1 ++ Q2) ++ z.2.1 = (z.1 ++ Q1) ++ (Q2 ++ z.2.1) := by simp
    rw [e] at hc ⊢
    have hl := FatD.merge_left (C' := 45) f1 n1 e1 d1z s1 t1 (chain_left hc) hmz le_rfl (by omega)
    have hr := FatD.merge_right (C' := 45) f2 n2 e2 d2z s2 t2 (chain_right hc) hmz le_rfl (by omega)
    exact hl.append hr

theorem diam_box {B : Box} {Z : List Cell} (hZ : ∀ p ∈ Z, B.mem p) :
    ∀ x ∈ Z, ∀ y ∈ Z, d1 x y ≤ B.w + B.h := fun x hx y hy => by
  have := d1_box (hZ x hx) (hZ y hy); omega

theorem ringO_fat {n W ws y0 H V : ℕ} {s t : Cell} {P : List Cell} (h : ringO n W ws y0 H V s t = some P)
    {c m : ℕ} (hcS : c ≤ ws) (hcA : c ≤ W ∧ c ≤ V - y0 - H) (hws : ws ≤ V - y0)
    (hmz : m * (W + H + 1 + 2 * c) ≤ 2 * (c * c)) : FatD m 45 P := by
  have hc := (cover1_facts (ringO_sound h)).2.1
  unfold ringO at h
  dsimp only at h
  split_ifs at h with hg
  obtain ⟨g1, g2, g3, g4, -, -⟩ := hg
  obtain ⟨pa, hpa, h⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨pb, hpb, h⟩ := List.exists_of_findSome?_eq_some h
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨z, hz, h⟩ := h
  obtain ⟨ry, hry, h⟩ := List.exists_of_findSome?_eq_some h
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨PS, hPS, PA, hPA, rfl⟩ := h
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpa hpb hry
  have hpa2 : y0 ≤ pa.2 ∧ pa.2 ≤ y0 + 1 := by rcases hpa with rfl | rfl <;> dsimp only <;> omega
  have hpb1 : pb.1 ≤ 1 := by rcases hpb with rfl | rfl <;> dsimp only <;> omega
  obtain ⟨s1, s2, e1, e2, m1, m2, t1, t2⟩ := wAt_dil hz
  have oS : Opp ⟨W, y0, ws, V - y0⟩ (W, pa.2) (W, ry) :=
    opp_bot (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
  have oA : Opp ⟨0, y0 + H, W, V - y0 - H⟩ (W - 1, ry) (pb.1, y0 + H) :=
    opp_diag (k := (true, true)) (by dsimp only; omega) (by dsimp only; omega)
      ⟨by simp only [Box.mem]; omega, by simp only [cond]; omega⟩
      ⟨by simp only [Box.mem]; omega, by simp only [cond, Bool.not_true]; omega⟩
  have fS := lcGo_fat n _ _ _ _ hPS c (Or.inr (Or.inr ⟨oS, by dsimp only; omega⟩))
  have fA := lcGo_fat n _ _ _ _ hPA c (Or.inr (Or.inr ⟨oA, by dsimp only; omega⟩))
  have nS := (cover1_facts (lcGo_sound n _ _ _ _ hPS)).1
  have nA := (cover1_facts (lcGo_sound n _ _ _ _ hPA)).1
  exact ringJoin_fat fS fA nS nA s1 s2 t1 t2 e1 e2 (diam_box m1) (diam_box m2) hc hmz

theorem ringP_fat {n W ws a H V : ℕ} {s t : Cell} {P : List Cell} (h : ringP n W ws a H V s t = some P)
    {c m : ℕ} (hcD : c ≤ W ∧ c ≤ a) (hcS : c ≤ ws) (hws : ws ≤ V)
    (hcA : c + 1 ≤ min W (V - a - H) / 2) (hmz : m * (W + H + 1 + 2 * c) ≤ 2 * (c * c)) :
    FatD m 45 P := by
  have hc := (cover1_facts (ringP_sound h)).2.1
  unfold ringP at h
  dsimp only at h
  split_ifs at h with hg
  obtain ⟨g1, g2, g3, g4, g5, -, -⟩ := hg
  obtain ⟨pa, -, h⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨pb, hpb, h⟩ := List.exists_of_findSome?_eq_some h
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨z, hz, h⟩ := h
  obtain ⟨dy, hdy, h⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨sy, hsy, h⟩ := List.exists_of_findSome?_eq_some h
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨PD, hPD, PS, hPS, PA, hPA, rfl⟩ := h
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpb hdy hsy
  have hpb1 : pb.1 ≤ 1 := by rcases hpb with rfl | rfl <;> dsimp only <;> omega
  obtain ⟨s1, s2, e1, e2, m1, m2, t1, t2⟩ := wAt_dil hz
  have oD : Opp ⟨0, 0, W, a⟩ (pb.1, a - 1) (W - 1, dy) :=
    opp_diag (k := (false, true)) (by dsimp only; omega) (by dsimp only; omega)
      ⟨by simp only [Box.mem]; omega, by simp only [cond]; omega⟩
      ⟨by simp only [Box.mem]; omega, by simp only [cond, Bool.not_true, Bool.not_false]; omega⟩
  have oS : Opp ⟨W, 0, ws, V⟩ (W, dy) (W, sy) :=
    opp_bot (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
  have fD := lcGo_fat n _ _ _ _ hPD c (Or.inr (Or.inr ⟨oD, by dsimp only; omega⟩))
  have fS := lcGo_fat n _ _ _ _ hPS c (Or.inr (Or.inr ⟨oS, by dsimp only; omega⟩))
  have fA := lcGo_fat n _ _ _ _ hPA c (Or.inr (Or.inl (by dsimp only; omega)))
  have nD := (cover1_facts (lcGo_sound n _ _ _ _ hPD)).1
  have nS := (cover1_facts (lcGo_sound n _ _ _ _ hPS)).1
  have nA := (cover1_facts (lcGo_sound n _ _ _ _ hPA)).1
  exact ringJoin_fat (fA.reverse.append fS.reverse) fD.reverse
    (append_ne_nil (reverse_ne_nil nA)) (reverse_ne_nil nD) s1 s2 t1 t2 e1 e2 (diam_box m1)
    (diam_box m2) hc hmz

/-! ## Long one-interior jobs -/

/-- A mirror of the box at the origin keeps a chain of dense blocks. -/
theorem fatD_mirror {U V m C : ℕ} {k : Bool × Bool} {P : List Cell} (h : FatD m C P)
    (hP : ∀ x ∈ P, (boxO U V).mem x) : FatD m C (P.map (ffr (boxO U V) k false)) := by
  rw [ffr_boxO]
  exact h.map
    (fun x hx y hy => d1_fto (by simpa [fU, fV, boxO] using hP x hx)
      (by simpa [fU, fV, boxO] using hP y hy))
    (fun x hx y hy => d2sq_fto (by simpa [fU, fV, boxO] using hP x hx)
      (by simpa [fU, fV, boxO] using hP y hy))

/-- The arithmetic of a ring in a box of short side `U`: corner pieces of
sides at least `U / 4`, two-path box of half perimeter at most `3U + 4`. -/
theorem ring_dens_nums {m U : ℕ} (hm1 : 1 ≤ m) (hm : 28 * m + 12 ≤ U) :
    m * (3 * U + 5 + 2 * (U / 4)) ≤ 2 * (U / 4 * (U / 4)) := by
  obtain ⟨c, hc1, hc2⟩ : ∃ c, 4 * c ≤ U ∧ U < 4 * c + 4 := ⟨U / 4, by omega, by omega⟩
  have e : U / 4 = c := by omega
  rw [e]
  have h7 : 7 * m + 3 ≤ c := by omega
  have h3 : 3 * U + 5 + 2 * c ≤ 14 * c + 14 := by omega
  calc m * (3 * U + 5 + 2 * c) ≤ m * (14 * c + 14) := Nat.mul_le_mul_left _ h3
    _ ≤ 2 * (c * c) := by nlinarith

/-- The arithmetic of a ring with a part below, corner pieces of sides at
least `U / 6 - 1`. -/
theorem ringP_dens_nums {m U : ℕ} (hm1 : 1 ≤ m) (hm : 60 * m + 18 ≤ U) :
    m * (3 * U + 5 + 2 * (U / 6 - 1)) ≤ 2 * ((U / 6 - 1) * (U / 6 - 1)) := by
  obtain ⟨c, hc1, hc2⟩ : ∃ c, 6 * (c + 1) ≤ U ∧ U < 6 * c + 12 := ⟨U / 6 - 1, by omega, by omega⟩
  have e : U / 6 - 1 = c := by omega
  rw [e]
  have h10 : 10 * m + 2 ≤ c := by omega
  have h3 : 3 * U + 5 + 2 * c ≤ 20 * c + 38 := by omega
  calc m * (3 * U + 5 + 2 * c) ≤ m * (20 * c + 38) := Nat.mul_le_mul_left _ h3
    _ ≤ 2 * (c * c) := by nlinarith

set_option maxHeartbeats 4000000 in
theorem lsCan_fat {n U V : ℕ} {ls : Box → Cell → Cell → Option (List Cell)}
    {p0 x : Cell} {P : List Cell} {m : ℕ}
    (hlsf : ∀ B p x P, ls B p x = some P → U / 2 - 1 ≤ min B.w B.h → FatD m 45 P)
    (h : lsCan (lcGo (n + 1)) ls (n + 1) U V p0 x = some P)
    (hUV : 3 * U < V) (hm1 : 1 ≤ m) (hm : 28 * m + 12 ≤ U) : FatD m 45 P := by
  have hab : 8 ≤ abL U ∧ (U + 2) / 3 ≤ abL U ∧ abL U ≤ U / 3 + 8 := by unfold abL; omega
  have lc8 : ∀ B a b Q, lcGo (n + 1) B a b = some Q → m + 1 ≤ min B.w B.h / 2 → FatD m 45 Q :=
    fun B a b Q hQ h2 => (lcGo_fat _ _ _ _ _ hQ m (Or.inr (Or.inl h2))).fatD.mono le_rfl (by norm_num)
  have rn2 := ring_dens_nums hm1 hm
  have wsf : ∀ ws ∈ wsL U, U / 4 ≤ ws ∧ ws ≤ U / 2 + 1 := by
    intro ws hws
    simp only [wsL, List.mem_cons, List.mem_nil_iff, or_false] at hws
    omega
  unfold lsCan at h
  dsimp only at h
  by_cases hg : (boxO U V).mem p0 ∧ (boxO U V).mem x
  swap
  · simp only [hg, not_false_eq_true, ↓reduceIte, reduceCtorEq] at h
  simp only [hg, and_self, not_true_eq_false, ↓reduceIte] at h
  obtain ⟨hp, hx⟩ := hg
  simp only [Option.orElse_eq_some] at h
  rcases h with h | ⟨-, h | ⟨-, h | ⟨-, h | ⟨-, h⟩⟩⟩⟩
  · -- x next to a corner
    split_ifs at h
    exact lc8 _ _ _ _ h (by simp only [boxO]; omega)
  · -- top part
    obtain ⟨ht, hht, h⟩ := List.exists_of_findSome?_eq_some h
    split_ifs at h with hc
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨P1, h1, P2, h2, rfl⟩ := h
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hht
    have hht2 : U ≤ ht := by omega
    refine (lc8 _ _ _ _ h1 (by dsimp only; omega)).append (FatD.single ?_)
    exact blkD_of_cover (onePath_sound h2) ((onePath_dil h2).2.mono (by norm_num))
      (by dsimp only; omega) (by dsimp only; omega)
  · -- ring with p in the two-path box
    obtain ⟨ws, hws, h⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨dh, hdh, h⟩ := List.exists_of_findSome?_eq_some h
    split_ifs at h with hc
    have hw := wsf ws hws
    have hW : 4 * (U - ws) ≤ 3 * U + 3 := by omega
    refine ringO_fat h (c := U / 4) (by omega) ⟨by omega, by omega⟩ (by omega)
      ((Nat.mul_le_mul_left m (by omega)).trans rn2)
  · -- ring with a corner job below the two-path box
    obtain ⟨Q, hQ, rfl⟩ := Option.map_eq_some_iff.1 h
    have key : ∀ p' x' : Cell,
        ((wsL U).findSome? fun ws => [0, 1].findSome? fun dh => [0, 1].findSome? fun da =>
          if clampN (x'.2 - (U - ws + dh) / 2) (max 8 ((U + 2) / 3)) (V - 4 - (U - ws + dh)) + da ≤ x'.2 ∧
              x'.2 < clampN (x'.2 - (U - ws + dh) / 2) (max 8 ((U + 2) / 3)) (V - 4 - (U - ws + dh)) +
                da + (U - ws + dh) ∧
              clampN (x'.2 - (U - ws + dh) / 2) (max 8 ((U + 2) / 3)) (V - 4 - (U - ws + dh)) +
                da + (U - ws + dh) + abL U ≤ V then
            [0, 1].findSome? fun ex =>
              (lcGo (n + 1) ⟨0, 0, U, clampN (x'.2 - (U - ws + dh) / 2) (max 8 ((U + 2) / 3))
                  (V - 4 - (U - ws + dh)) + da⟩ p'
                  (ex, clampN (x'.2 - (U - ws + dh) / 2) (max 8 ((U + 2) / 3)) (V - 4 - (U - ws + dh)) +
                    da - 1)).bind fun P0 =>
                (ringO (n + 1) (U - ws) ws (clampN (x'.2 - (U - ws + dh) / 2) (max 8 ((U + 2) / 3))
                    (V - 4 - (U - ws + dh)) + da) (U - ws + dh) V
                    (ex, clampN (x'.2 - (U - ws + dh) / 2) (max 8 ((U + 2) / 3)) (V - 4 - (U - ws + dh)) +
                      da) x').map fun P1 => P0 ++ P1
          else none) = some Q →
          FatD m 45 Q ∧ ∀ y ∈ Q, (boxO U V).mem y := by
      rintro p' x' hq
      obtain ⟨ws, hws, hq⟩ := List.exists_of_findSome?_eq_some hq
      obtain ⟨dh, hdh, hq⟩ := List.exists_of_findSome?_eq_some hq
      obtain ⟨da, hda, hq⟩ := List.exists_of_findSome?_eq_some hq
      have haa : max 8 ((U + 2) / 3) ≤
          clampN (x'.2 - (U - ws + dh) / 2) (max 8 ((U + 2) / 3)) (V - 4 - (U - ws + dh)) + da := by
        unfold clampN; omega
      generalize clampN (x'.2 - (U - ws + dh) / 2) (max 8 ((U + 2) / 3)) (V - 4 - (U - ws + dh)) + da = a
        at hq haa
      split_ifs at hq with hc
      obtain ⟨ex, -, hq⟩ := List.exists_of_findSome?_eq_some hq
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hq
      obtain ⟨P0, h0, P1, h1, rfl⟩ := hq
      have hw := wsf ws hws
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hdh
      obtain ⟨-, -, m1⟩ := cover1_facts (ringO_sound h1)
      have g1 := ringO_guard h1
      obtain ⟨-, -, m0⟩ := cover1_facts (lcGo_sound _ _ _ _ _ h0)
      have f0 := lc8 _ _ _ _ h0 (by dsimp only; omega)
      have f1 := ringO_fat h1 (c := U / 4) (m := m) (by omega) ⟨by omega, by omega⟩ (by omega)
        ((Nat.mul_le_mul_left m (by omega)).trans rn2)
      refine ⟨f0.append f1, ?_⟩
      intro y hy
      rcases List.mem_append.1 hy with hy | hy
      · have := m0 y hy; simp only [Box.mem] at this; simp only [boxO, Box.mem]; omega
      · have := m1 y hy; simp only [Box.mem] at this; simp only [boxO, Box.mem]; omega
    by_cases hmx : U / 2 ≤ x.1
    · simp only [hmx, decide_true, ↓reduceIte] at hQ ⊢
      obtain ⟨f, mQ⟩ := key _ _ hQ
      exact fatD_mirror f mQ
    · simp only [hmx, decide_false, Bool.false_eq_true, ↓reduceIte] at hQ ⊢
      exact (key _ _ hQ).1
  · -- column split
    obtain ⟨c0, hc0, h⟩ := List.exists_of_findSome?_eq_some h
    split_ifs at h with hc
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨P1, h1, P2, h2, rfl⟩ := h
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hc0
    exact (lc8 _ _ _ _ h1 (by dsimp only; omega)).append
      (hlsf _ _ _ _ h2 (by dsimp only; omega))

/-- The frame of a long one-interior job: short side, long side. -/
theorem ls_frame' {B : Box} (h20 : 4 ≤ min B.w B.h) (hns : ¬ ShapeOK B) :
    fU B (lsw B) = min B.w B.h ∧ 3 * fU B (lsw B) < fV B (lsw B) := by
  obtain ⟨eU, eV⟩ := fU_lsw B
  unfold ShapeOK at hns
  refine ⟨eU, ?_⟩
  rw [eU, eV]
  omega

/-- A one-interior job solved by `onePath` on a box with both sides at least `m`. -/
theorem onePath_fatD {m : ℕ} {B : Box} {p x : Cell} {P : List Cell} (h : onePath B p x = some P)
    (hm : m ≤ min B.w B.h) : FatD m 45 P :=
  FatD.single (blkD_of_cover (onePath_sound h) ((onePath_dil h).2.mono (by norm_num))
    (hm.trans (min_le_left _ _)) (hm.trans (min_le_right _ _)))

theorem lsGo1_fat : ∀ n (B : Box) (p x : Cell) (P : List Cell), lsGo1 n B p x = some P →
    ∀ m, 1 ≤ m → 28 * m + 12 ≤ min B.w B.h → FatD m 45 P := by
  intro n B p x P h m hm1 hm
  cases n with
  | zero => simp [lsGo1] at h
  | succ n =>
    simp only [lsGo1] at h
    split_ifs at h with h1 h2
    · exact onePath_fatD h (by omega)
    · split at h
      · simp at h
      · next k hk =>
        obtain ⟨Q, hQ, rfl⟩ := Option.map_eq_some_iff.1 h
        have hn : GoodS (fun _ _ _ => (none : Option (List Cell))) := fun _ _ _ _ h0 => by simp at h0
        obtain ⟨eU, e3⟩ := ls_frame' (B := B) (by omega) h1
        have fQ := lsCan_fat (fun _ _ _ _ h0 _ => by simp at h0) hQ e3 hm1 (by rw [eU]; exact hm)
        have cQ := lsCan_sound (lcGo_sound (n + 1)) hn hQ
        exact fQ.map
          (fun x hx y hy => d1_fto ((cover1_facts cQ).2.2 x hx) ((cover1_facts cQ).2.2 y hy))
          (fun x hx y hy => d2sq_fto ((cover1_facts cQ).2.2 x hx) ((cover1_facts cQ).2.2 y hy))

/-- **Long one-interior jobs are chains of dense blocks.** -/
theorem lsGo_fat : ∀ n (B : Box) (p x : Cell) (P : List Cell), lsGo n B p x = some P →
    ∀ m, 1 ≤ m → 56 * m + 26 ≤ min B.w B.h → FatD m 45 P := by
  intro n B p x P h m hm1 hm
  cases n with
  | zero => simp [lsGo] at h
  | succ n =>
    simp only [lsGo] at h
    split_ifs at h with h1 h2
    · exact onePath_fatD h (by omega)
    · split at h
      · simp at h
      · next k hk =>
        obtain ⟨Q, hQ, rfl⟩ := Option.map_eq_some_iff.1 h
        obtain ⟨eU, e3⟩ := ls_frame' (B := B) (by omega) h1
        have fQ := lsCan_fat (fun B' p' x' P' h' hmin =>
            lsGo1_fat n B' p' x' P' h' m hm1 (by rw [eU] at hmin; omega))
          hQ e3 hm1 (by rw [eU]; omega)
        have cQ := lsCan_sound (lcGo_sound (n + 1)) (lsGo1_sound n) hQ
        exact fQ.map
          (fun x hx y hy => d1_fto ((cover1_facts cQ).2.2 x hx) ((cover1_facts cQ).2.2 y hy))
          (fun x hx y hy => d2sq_fto ((cover1_facts cQ).2.2 x hx) ((cover1_facts cQ).2.2 y hy))

/-- When `B.w ≤ 3 * B.h` (as in `ltSplit` and `bandCan` where height is at least `U / 3`),
`lsGo` only needs `60 * m + 18 ≤ B.w` (`2 ≤ m`): if `B.h ≤ 3 * B.w` then `ShapeOK B`
short-circuits to a single `onePath` block; otherwise `min B.w B.h = B.w ≥ 56 * m + 26`. -/
theorem lsGo_fat_wide {n : ℕ} {B : Box} {p x : Cell} {P : List Cell} (h : lsGo n B p x = some P)
    {m : ℕ} (hm2 : 2 ≤ m) (hw : 60 * m + 18 ≤ B.w) (h3 : B.w ≤ 3 * B.h) : FatD m 45 P := by
  cases n with
  | zero => simp [lsGo] at h
  | succ n =>
    by_cases hsh : ShapeOK B
    · simp only [lsGo, hsh, ↓reduceIte] at h
      exact onePath_fatD h (by omega)
    · have hmin : 56 * m + 26 ≤ min B.w B.h := by
        unfold ShapeOK at hsh
        omega
      exact lsGo_fat (n + 1) B p x P h m (by omega) hmin

/-! ## Both ends interior -/

theorem ltSplit_fat {n U V : ℕ} {s t : Cell} {P : List Cell} (h : ltSplit n U V s t = some P)
    {m : ℕ} (hm2 : 2 ≤ m) (hm : 60 * m + 18 ≤ U) : FatD m 45 P := by
  have hab : 8 ≤ abL U ∧ (U + 2) / 3 ≤ abL U := by unfold abL; omega
  unfold ltSplit at h
  dsimp only at h
  obtain ⟨Q, hQ, rfl⟩ := Option.map_eq_some_iff.1 h
  generalize hlo : (if s.2 ≤ t.2 then s else t) = lo at hQ
  generalize hhi : (if s.2 ≤ t.2 then t else s) = hi at hQ
  have key : FatD m 45 Q := by
    obtain ⟨m', -, hQ⟩ := List.exists_of_findSome?_eq_some hQ
    split_ifs at hQ with hc
    obtain ⟨jx, -, hQ⟩ := List.exists_of_findSome?_eq_some hQ
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hQ
    obtain ⟨P1, h1, P2, h2, rfl⟩ := hQ
    have f1 := lsGo_fat_wide h1 hm2 (by dsimp only; omega) (by dsimp only; omega)
    have f2 := lsGo_fat_wide h2 hm2 (by dsimp only; omega) (by dsimp only; omega)
    exact f1.reverse.append f2
  split_ifs
  · exact key
  · exact key.reverse

/-- A band piece that covers a box with sides at least `m`. -/
theorem blk_piece {m : ℕ} {B : Box} {a b : Cell} {P : List Cell} (hc : Cover B [(a, b)] [P])
    (hs : SegB 45 P) (hw : m ≤ B.w) (hh : m ≤ B.h) : BlkD m 45 P :=
  blkD_of_cover hc hs hw hh

set_option maxHeartbeats 4000000 in
theorem bandCan_fat {n U V : ℕ} {s t : Cell} {P : List Cell} (h : bandCan n U V s t = some P)
    {m : ℕ} (hm2 : 2 ≤ m) (hm : 60 * m + 18 ≤ U) : FatD m 45 P := by
  have hab : 8 ≤ abL U ∧ (U + 2) / 3 ≤ abL U := by unfold abL; omega
  unfold bandCan at h
  dsimp only at h
  obtain ⟨dh, -, h⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨da, -, h⟩ := List.exists_of_findSome?_eq_some h
  have hH3 : U / 3 ≤ max 4 (if min s.2 t.2 ≤ max 8 ((U + 2) / 3) then max (max s.2 t.2 + 1) (U / 3)
      else max (max s.2 t.2 - min s.2 t.2 + 1) (U / 3)) + dh := by split_ifs <;> omega
  generalize max 4 (if min s.2 t.2 ≤ max 8 ((U + 2) / 3) then max (max s.2 t.2 + 1) (U / 3)
    else max (max s.2 t.2 - min s.2 t.2 + 1) (U / 3)) + dh = H at h hH3
  have haa : (if min s.2 t.2 ≤ max 8 ((U + 2) / 3) then 0 else clampN (min s.2 t.2 -
      (H - (max s.2 t.2 - min s.2 t.2 + 1)) / 2) (max 8 ((U + 2) / 3)) (V - 4 - H) + da) ≠ 0 →
      max 8 ((U + 2) / 3) ≤ (if min s.2 t.2 ≤ max 8 ((U + 2) / 3) then 0 else clampN (min s.2 t.2 -
      (H - (max s.2 t.2 - min s.2 t.2 + 1)) / 2) (max 8 ((U + 2) / 3)) (V - 4 - H) + da) := by
    intro h0
    split_ifs at h0 ⊢
    · exact absurd rfl h0
    · unfold clampN; omega
  generalize (if min s.2 t.2 ≤ max 8 ((U + 2) / 3) then 0 else clampN (min s.2 t.2 -
    (H - (max s.2 t.2 - min s.2 t.2 + 1)) / 2) (max 8 ((U + 2) / 3)) (V - 4 - H) + da) = a at h haa
  split_ifs at h with hbad ha
  · generalize max 4 ((H + 2) / 3) = cw at h
    obtain ⟨d1, -, h⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨d2, -, h⟩ := List.exists_of_findSome?_eq_some h
    generalize max (max (s.1 + 1) cw) (min (U / 3) (t.1 - cw)) + d1 = c1 at h
    split_ifs at h with hb2
    obtain ⟨u, -, h⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨v, -, h⟩ := List.exists_of_findSome?_eq_some h
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨P1, h1, P2, h2, P3, h3, rfl⟩ := h
    have sL : ShapeOK ⟨0, 0, c1, H⟩ := by by_contra hc; exact hb2 (Or.inr (Or.inr (Or.inr (Or.inl hc))))
    have sR : ShapeOK ⟨c1, 0, U - c1, H⟩ := by
      by_contra hc; exact hb2 (Or.inr (Or.inr (Or.inr (Or.inr hc))))
    have sL' := sL
    have sR' := sR
    unfold ShapeOK at sL' sR'
    dsimp only at sL' sR'
    have b1 := blk_piece (m := m) (onePath_sound h1) ((onePath_dil h1).2.mono (by norm_num))
      (by dsimp only; omega) (by dsimp only; omega)
    have b3 := blk_piece (m := m) (onePath_sound h3) ((onePath_dil h3).2.mono (by norm_num))
      (by dsimp only; omega) (by dsimp only; omega)
    have f2 : FatD m 45 P2 := (lcGo_fat n _ _ _ _ h2 m
      (Or.inr (Or.inl (by dsimp only; omega)))).fatD
    exact ((FatD.single b1).reverse.append f2).append (FatD.single b3)
  · generalize max 4 ((H + 2) / 3) = cw at h
    obtain ⟨d1, -, h⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨d2, -, h⟩ := List.exists_of_findSome?_eq_some h
    generalize max (max (s.1 + 1) cw) (min (U / 3) (t.1 - cw)) + d1 = c1 at h
    generalize min (min t.1 (U - cw)) (max (U - U / 3) (c1 + cw)) - d2 = c2 at h
    split_ifs at h with hb2
    obtain ⟨u, -, h⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨v, -, h⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨z, -, h⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨y, -, h⟩ := List.exists_of_findSome?_eq_some h
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨P1, h1, P2, h2, P3, h3, P4, h4, P5, h5, rfl⟩ := h
    have ha8 := haa ha
    have sL : ShapeOK ⟨0, a, c1, H⟩ := by by_contra hc; exact hb2 (Or.inr (Or.inr (Or.inl hc)))
    have sM : ShapeOK ⟨c1, a, c2 - c1, H⟩ := by
      by_contra hc; exact hb2 (Or.inr (Or.inr (Or.inr (Or.inl hc))))
    have sR : ShapeOK ⟨c2, a, U - c2, H⟩ := by
      by_contra hc; exact hb2 (Or.inr (Or.inr (Or.inr (Or.inr hc))))
    have sL' := sL
    have sM' := sM
    have sR' := sR
    unfold ShapeOK at sL' sM' sR'
    dsimp only at sL' sM' sR'
    have b1 := blk_piece (m := m) (onePath_sound h1) ((onePath_dil h1).2.mono (by norm_num))
      (by dsimp only; omega) (by dsimp only; omega)
    have b3 := blk_piece (m := m) (cGo_sound h3) ((cGo_dil h3).1.segB.mono (by norm_num))
      (by dsimp only; omega) (by dsimp only; omega)
    have b5 := blk_piece (m := m) (onePath_sound h5) ((onePath_dil h5).2.mono (by norm_num))
      (by dsimp only; omega) (by dsimp only; omega)
    have f2 := lsGo_fat_wide h2 hm2 (by dsimp only; omega) (by dsimp only; omega)
    have f4 := lsGo_fat_wide h4 hm2 (by dsimp only; omega) (by dsimp only; omega)
    exact (((((FatD.single b1).reverse.append f2).append (FatD.single b3)).append f4.reverse).append
      (FatD.single b5))

set_option maxHeartbeats 2000000 in
theorem ringCan_fat {n U V : ℕ} {s t : Cell} {P : List Cell} (h : ringCan n U V s t = some P)
    {m : ℕ} (hm2 : 2 ≤ m) (hm : 60 * m + 18 ≤ U) : FatD m 45 P := by
  have hab : 8 ≤ abL U ∧ (U + 2) / 3 ≤ abL U := by unfold abL; omega
  have rn2 := ring_dens_nums (m := m) (U := U) (by omega) (by omega)
  have rp2 := ringP_dens_nums (by omega) hm
  unfold ringCan at h
  dsimp only at h
  obtain ⟨ws, hws, h⟩ := List.exists_of_findSome?_eq_some h
  simp only [wsL, List.mem_cons, List.mem_nil_iff, or_false] at hws
  split_ifs at h with hw
  simp only [Option.orElse_eq_some] at h
  rcases h with h | ⟨-, h⟩
  · obtain ⟨dh, -, h⟩ := List.exists_of_findSome?_eq_some h
    split_ifs at h with hc
    have hW : 4 * (U - ws) ≤ 3 * U + 3 := by omega
    exact ringO_fat h (c := U / 4) (by omega) ⟨by omega, by omega⟩ (by omega)
      ((Nat.mul_le_mul_left m (by omega)).trans rn2)
  · obtain ⟨dh, -, h⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨da, -, h⟩ := List.exists_of_findSome?_eq_some h
    split_ifs at h with ha2 hc hc
    · have hW : 4 * (U - ws) ≤ 3 * U + 3 := by omega
      exact ringP_fat h (c := U / 6 - 1) ⟨by omega, by omega⟩ (by omega) (by omega) (by omega)
        ((Nat.mul_le_mul_left m (by omega)).trans rp2)
    · have hW : 4 * (U - ws) ≤ 3 * U + 3 := by omega
      exact ringP_fat h (c := U / 6 - 1) ⟨by omega, by omega⟩ (by omega) (by omega) (by omega)
        ((Nat.mul_le_mul_left m (by omega)).trans rp2)

theorem bandPart_fat {n U V : ℕ} {f1 f2 : Cell} {Q : List Cell}
    (h : (if f1.1 < f2.1 then bandCan n U V f1 f2
      else if f2.1 < f1.1 then (bandCan n U V f2 f1).map List.reverse else none) = some Q)
    {m : ℕ} (hm2 : 2 ≤ m) (hm : 60 * m + 18 ≤ U) : FatD m 45 Q := by
  split_ifs at h with ha hb
  · exact bandCan_fat h hm2 hm
  · obtain ⟨R, hR, rfl⟩ := Option.map_eq_some_iff.1 h
    exact (bandCan_fat hR hm2 hm).reverse

theorem ringPart_fat {n U V : ℕ} {f1 f2 : Cell} {Q : List Cell}
    (h : ([false, true].findSome? fun sd =>
         if sd then (ringCan n U V (ffr (boxO U V) (true, false) false f1)
            (ffr (boxO U V) (true, false) false f2)).map (List.map (ffr (boxO U V) (true, false) false))
         else ringCan n U V f1 f2) = some Q)
    {m : ℕ} (hm2 : 2 ≤ m) (hm : 60 * m + 18 ≤ U) : FatD m 45 Q := by
  obtain ⟨sd, -, h⟩ := List.exists_of_findSome?_eq_some h
  split_ifs at h with hsd
  · obtain ⟨R, hR, rfl⟩ := Option.map_eq_some_iff.1 h
    exact fatD_mirror (ringCan_fat hR hm2 hm) (cover1_facts (ringCan_sound hR)).2.2
  · exact ringCan_fat h hm2 hm

theorem ltCan_fat {n U V : ℕ} {s t : Cell} {P : List Cell} (h : ltCan n U V s t = some P)
    {m : ℕ} (hm2 : 2 ≤ m) (hm : 60 * m + 18 ≤ U) : FatD m 45 P := by
  unfold ltCan at h
  dsimp only at h
  by_cases hg : (boxO U V).mem s ∧ (boxO U V).mem t
  swap
  · simp only [hg, not_false_eq_true, ↓reduceIte, reduceCtorEq] at h
  simp only [hg, and_self, not_true_eq_false, ↓reduceIte] at h
  obtain ⟨hs, ht⟩ := hg
  simp only [Option.orElse_eq_some] at h
  rcases h with h | ⟨-, h⟩
  · exact ltSplit_fat h hm2 hm
  · obtain ⟨fl, -, h⟩ := List.exists_of_findSome?_eq_some h
    simp only [Option.orElse_eq_some] at h
    cases fl
    · simp only [Bool.false_eq_true, ↓reduceIte, Option.map_id'] at h
      rcases h with h | ⟨-, h⟩
      · exact bandPart_fat h hm2 hm
      · exact ringPart_fat h hm2 hm
    · simp only [↓reduceIte] at h
      have hs' : (boxO U V).mem (ffr (boxO U V) (false, true) false s) :=
        ffr_mem (B := boxO U V) (k := (false, true)) (sw := false) hs
      have ht' : (boxO U V).mem (ffr (boxO U V) (false, true) false t) :=
        ffr_mem (B := boxO U V) (k := (false, true)) (sw := false) ht
      rcases h with h | ⟨-, h⟩
      · obtain ⟨Q, hQ, rfl⟩ := Option.map_eq_some_iff.1 h
        exact fatD_mirror (bandPart_fat hQ hm2 hm) (cover1_facts (bandPart_sound hQ)).2.2
      · obtain ⟨Q, hQ, rfl⟩ := Option.map_eq_some_iff.1 h
        exact fatD_mirror (ringPart_fat hQ hm2 hm) (cover1_facts (ringPart_sound hs' ht' hQ)).2.2

theorem ltGo_fat {B : Box} {s t : Cell} {P : List Cell} (h : ltGo B s t = some P)
    {m : ℕ} (hm2 : 2 ≤ m) (hm : 60 * m + 18 ≤ min B.w B.h) : FatD m 45 P := by
  obtain ⟨eU, -⟩ := fU_lsw B
  unfold ltGo at h
  dsimp only at h
  by_cases hg : B.mem s ∧ B.mem t
  swap
  · simp only [hg, not_false_eq_true, ↓reduceIte, reduceCtorEq] at h
  simp only [hg, and_self, not_true_eq_false, ↓reduceIte] at h
  obtain ⟨Q, hQ, rfl⟩ := Option.map_eq_some_iff.1 h
  have fQ := ltCan_fat hQ hm2 (by rw [eU]; exact hm)
  have cQ := ltCan_sound hQ
  exact fQ.map
    (fun x hx y hy => d1_fto ((cover1_facts cQ).2.2 x hx) ((cover1_facts cQ).2.2 y hy))
    (fun x hx y hy => d2sq_fto ((cover1_facts cQ).2.2 x hx) ((cover1_facts cQ).2.2 y hy))

/-- **Long-box paths are chains of dense blocks**: blocks dense for `m`
(`m (d1(x, y) + 1) ≤ 2 · cells` inside a block, at least `m²` cells), every
segment of a block with squared Euclidean end distance at most `45` times its
length, when `2 ≤ m` and the short side is at least `60 m + 18`. -/
theorem longPath_fat {B : Box} {s t : Cell} {P : List Cell} (h : longPath B s t = some P)
    {m : ℕ} (hm2 : 2 ≤ m) (hm : 60 * m + 18 ≤ min B.w B.h) : FatD m 45 P := by
  unfold longPath at h
  split_ifs at h with h1 h2
  · exact lsGo_fat _ _ _ _ _ h m (by omega) (by omega)
  · obtain ⟨Q, hQ, rfl⟩ := Option.map_eq_some_iff.1 h
    exact (lsGo_fat _ _ _ _ _ hQ m (by omega) (by omega)).reverse
  · exact ltGo_fat h hm2 hm

end StGilbert.Long
