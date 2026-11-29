/-
SPDX-License-Identifier: CC0-1.0
Dedicated to the public domain under CC0 1.0 Universal.
-/
import StGilbert.LongSound

/-!
# Long boxes: completeness of long corner jobs

`lcGo_complete`: on every box with both sides at least 4, between cells next
to two different corners with compatible colours, `lcGo` returns a path,
provided a long box with both ends on one short side has its short side at
least 8 (`InvLC`).
-/

namespace StGilbert.Long

open StGilbert.Two

/-- The ends are on opposite short sides of a box that is not square. -/
def LongOpp (B : Box) (ka kb : Bool × Bool) : Prop :=
  (B.w < B.h ∧ ka.2 ≠ kb.2) ∨ (B.h < B.w ∧ ka.1 ≠ kb.1)

/-- Invariant of a long corner job. -/
def InvLC (B : Box) (a b : Cell) : Prop :=
  4 ≤ B.w ∧ 4 ≤ B.h ∧ Compat B a b ∧
  ∃ ka kb : Bool × Bool, ka ≠ kb ∧ NearC B ka a ∧ NearC B kb b ∧
    (ShapeOK B ∨ 8 ≤ min B.w B.h ∨ LongOpp B ka kb)

theorem nearC_unique {B : Box} {k1 k2 : Bool × Bool} {p : Cell} (hw : 4 ≤ B.w) (hh : 4 ≤ B.h)
    (h1 : NearC B k1 p) (h2 : NearC B k2 p) : k1 = k2 := by
  obtain ⟨a1, a2⟩ := k1
  obtain ⟨b1, b2⟩ := k2
  obtain ⟨hm, h1⟩ := h1
  obtain ⟨-, h2⟩ := h2
  simp only [Box.mem] at hm
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> simp only [cond] at h1 h2 <;>
    first | rfl | omega

/-! ## The frame step -/

set_option maxHeartbeats 2000000 in
/-- A long corner job in its frame: both cuts keep the invariant. -/
theorem lcCan_some {go : Box → Cell → Cell → Option (List Cell)} {U V : ℕ} {a b : Cell}
    (hgo : ∀ B a b, B.w + B.h < U + V → InvLC B a b → (go B a b).isSome)
    (hU : 4 ≤ U) (hUV : 3 * U < V) (ha : a.1 + a.2 ≤ 1) (hbm : (boxO U V).mem b)
    (hb : min b.1 (U - (b.1 + 1)) + (V - (b.2 + 1)) ≤ 1 ∨ (U - (b.1 + 1) + b.2 ≤ 1 ∧ 8 ≤ U))
    (hc : Compat (boxO U V) a b) : (lcCan go U V a b).isSome := by
  obtain ⟨hc1, hc2⟩ := hc
  simp only [boxO, Box.mem] at hbm hc1 hc2
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  simp only at ha hbm hb hc1 hc2 ⊢
  unfold lcCan
  by_cases hbt : V ≤ b2 + 2
  · simp only [hbt, ↓reduceIte]
    generalize hm : (if U % 2 = 1 then V / 2 - V / 2 % 2 else V / 2) = m
    have hm1 : V / 2 - 1 ≤ m ∧ m ≤ V / 2 ∧ (U % 2 = 1 → m % 2 = 0) := by
      rw [← hm]; split_ifs with h <;> omega
    generalize hjx : (if b1 ≤ 1 then 0 else U - 2) = jx
    have hjx1 : jx = 0 ∨ jx = U - 2 := by rw [← hjx]; split_ifs <;> simp
    have hev : evenB (⟨0, 0, U, m⟩ : Box) := by
      unfold evenB; simp only
      rcases Nat.even_or_odd U with ⟨r, hr⟩ | ⟨r, hr⟩
      · subst hr; rw [show (r + r) * m = 2 * (r * m) by ring]; omega
      · have := hm1.2.2 (by omega); obtain ⟨q, hq⟩ : ∃ q, m = 2 * q := ⟨m / 2, by omega⟩
        subst hq; rw [show U * (2 * q) = 2 * (U * q) by ring]; omega
    generalize hj : pickC (jx, m - 1) (jx + 1, m - 1) (needC ⟨0, 0, U, m⟩ (a1, a2)) = j
    have hjc : col j = 1 - col (a1, a2) := by
      rw [← hj]; unfold needC; simp only [hev, ↓reduceIte]
      exact col_pickC (by simp only [col]; omega) (by simp only [col]; omega)
    have hj2 : j.2 = m - 1 := by rw [← hj]; exact pickC_snd _ _ _ _
    have hj1 : j.1 = jx ∨ j.1 = jx + 1 := by
      rw [← hj]; unfold pickC; split_ifs <;> simp
    obtain ⟨j1, j2⟩ := j
    simp only [col] at hjc hj2 hj1 ⊢
    refine bind_isSome (hgo _ _ _ (by simp only; omega) ?_) (fun P1 _ => map_isSome (hgo _ _ _
      (by simp only; omega) ?_))
    · -- lower half
      have hodd : ¬ (U % 2 = 1 ∧ m % 2 = 1) := by
        intro h; unfold evenB at hev; simp only at hev; rw [Nat.mul_mod, h.1, h.2] at hev; simp at hev
      refine ⟨hU, by simp only; omega, ⟨fun h => absurd h hodd, fun _ => by simp only [col]; omega⟩,
        (false, false), (decide (1 < j1), true), by simp, ?_, ?_, ?_⟩
      · refine ⟨by dsimp only [Box.mem]; omega, by dsimp only [cond]; omega⟩
      · refine ⟨by dsimp only [Box.mem]; omega, ?_⟩
        by_cases h1 : 1 < j1
        · simp only [h1, decide_true, cond]; omega
        · simp only [h1, decide_false, cond]; omega
      · by_cases h3 : m ≤ 3 * U
        · exact Or.inl ⟨hU, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩
        · exact Or.inr (Or.inr (Or.inl ⟨by simp only; omega, by simp⟩))
    · -- upper half
      have hjm : col (j1, m) = col (a1, a2) := by simp only [col]; omega
      refine ⟨hU, by dsimp only; omega, ⟨fun h => ?_, fun h => ?_⟩,
        (decide (1 < j1), false), (decide (1 < b1), true), by simp, ?_, ?_, ?_⟩
      · simp only at h
        have h' := hc1 ⟨h.1, by omega⟩
        refine ⟨by rw [hjm]; simp only at h' ⊢; omega, by simp only at h' ⊢; simp only [col] at h' ⊢; omega⟩
      · simp only at h
        rw [hjm]
        exact hc2 (fun h' => h ⟨h'.1, by omega⟩)
      · refine ⟨by dsimp only [Box.mem]; omega, ?_⟩
        by_cases h1 : 1 < j1
        · simp only [h1, decide_true, cond]; omega
        · simp only [h1, decide_false, cond]; omega
      · refine ⟨by dsimp only [Box.mem]; omega, ?_⟩
        by_cases h1 : 1 < b1
        · simp only [h1, decide_true, cond]; omega
        · simp only [h1, decide_false, cond]; omega
      · by_cases h3 : V - m ≤ 3 * U
        · exact Or.inl ⟨hU, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩
        · exact Or.inr (Or.inr (Or.inl ⟨by dsimp only; omega, by simp⟩))
  · -- cut along: both ends on the bottom side
    simp only [hbt, ↓reduceIte]
    have hb' : U - (b1 + 1) + b2 ≤ 1 ∧ 8 ≤ U := by omega
    generalize hcc : (if V % 2 = 1 then U / 2 - U / 2 % 2 else U / 2) = c
    have hc0 : (c = U / 2 ∨ c = U / 2 - U / 2 % 2) ∧ c ≤ U / 2 ∧ (V % 2 = 1 → c % 2 = 0) := by
      rw [← hcc]; split_ifs with h <;> omega
    have hev : evenB (⟨0, 0, c, V⟩ : Box) := by
      unfold evenB; simp only
      rcases Nat.even_or_odd V with ⟨r, hr⟩ | ⟨r, hr⟩
      · subst hr; rw [show c * (r + r) = 2 * (c * r) by ring]; omega
      · have := hc0.2.2 (by omega); obtain ⟨q, hq⟩ : ∃ q, c = 2 * q := ⟨c / 2, by omega⟩
        subst hq; rw [show 2 * q * V = 2 * (q * V) by ring]; omega
    generalize hj : pickC (c - 1, V - 1) (c - 1, V - 2) (needC ⟨0, 0, c, V⟩ (a1, a2)) = j
    have hjc : col j = 1 - col (a1, a2) := by
      rw [← hj]; unfold needC; simp only [hev, ↓reduceIte]
      exact col_pickC (by simp only [col]; omega) (by simp only [col]; omega)
    have hj1 : j.1 = c - 1 := by rw [← hj]; exact pickC_fst _ _ _ _
    have hj2 : j.2 = V - 1 ∨ j.2 = V - 2 := by
      rw [← hj]; unfold pickC; split_ifs <;> simp
    obtain ⟨j1, j2⟩ := j
    simp only [col] at hjc hj1 hj2 ⊢
    have hodd : ¬ (c % 2 = 1 ∧ V % 2 = 1) := by
      intro h; unfold evenB at hev; simp only at hev; rw [Nat.mul_mod, h.1, h.2] at hev; simp at hev
    refine bind_isSome (hgo _ _ _ (by simp only; omega) ?_) (fun P1 _ => map_isSome (hgo _ _ _
      (by simp only; omega) ?_))
    · refine ⟨by dsimp only; omega, by dsimp only; omega,
        ⟨fun h => absurd h hodd, fun _ => by simp only [col]; omega⟩,
        (false, false), (true, true), by simp, ?_, ?_, ?_⟩
      · exact ⟨by dsimp only [Box.mem]; omega, by dsimp only [cond]; omega⟩
      · exact ⟨by dsimp only [Box.mem]; omega, by dsimp only [cond]; omega⟩
      · by_cases h3 : V ≤ 3 * c
        · exact Or.inl ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega,
            by dsimp only; omega⟩
        · exact Or.inr (Or.inr (Or.inl ⟨by dsimp only; omega, by simp⟩))
    · have hjm : col (c, j2) = col (a1, a2) := by simp only [col]; omega
      refine ⟨by dsimp only; omega, by dsimp only; omega, ⟨fun h => ?_, fun h => ?_⟩,
        (false, true), (true, false), by simp, ?_, ?_, ?_⟩
      · simp only at h
        have h' := hc1 ⟨by omega, h.2⟩
        refine ⟨by rw [hjm]; simp only at h' ⊢; omega, by simp only at h' ⊢; simp only [col] at h' ⊢; omega⟩
      · simp only at h
        rw [hjm]
        exact hc2 (fun h' => h ⟨by omega, h'.2⟩)
      · exact ⟨by dsimp only [Box.mem]; omega, by dsimp only [cond]; omega⟩
      · exact ⟨by dsimp only [Box.mem]; omega, by dsimp only [cond]; omega⟩
      · by_cases h3 : V ≤ 3 * (U - c)
        · exact Or.inl ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega,
            by dsimp only; omega⟩
        · exact Or.inr (Or.inr (Or.inl ⟨by dsimp only; omega, by simp⟩))

/-! ## Frames -/

theorem compat_ffr {B : Box} {a b : Cell} (k : Bool × Bool) (sw : Bool) (ha : B.mem a) (hb : B.mem b)
    (hc : Compat B a b) : Compat (boxO (fU B sw) (fV B sw)) (ffr B k sw a) (ffr B k sw b) := by
  obtain ⟨hc1, hc2⟩ := hc
  obtain ⟨x0, y0, w, h⟩ := B
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  obtain ⟨k1, k2⟩ := k
  simp only [Box.mem] at ha hb hc1 hc2
  simp only [col] at hc1 hc2
  refine ⟨fun hh => ?_, fun hh => ?_⟩ <;>
    cases k1 <;> cases k2 <;> cases sw <;>
    simp only [ffr, fU, fV, boxO, cond, col, Bool.false_eq_true, ↓reduceIte] at hh ⊢ <;> omega

set_option maxHeartbeats 4000000 in
theorem lc_frame {B : Box} {a b : Cell} {k kb : Bool × Bool} (hw : 4 ≤ B.w) (hh : 4 ≤ B.h)
    (hns : ¬ ShapeOK B) (hka : NearC B k a) (hkb : NearC B kb b) (hne : k ≠ kb)
    (h3 : 8 ≤ min B.w B.h ∨ LongOpp B k kb) :
    4 ≤ fU B (lsw B) ∧ 3 * fU B (lsw B) < fV B (lsw B) ∧
    (ffr B k (lsw B) a).1 + (ffr B k (lsw B) a).2 ≤ 1 ∧
    (boxO (fU B (lsw B)) (fV B (lsw B))).mem (ffr B k (lsw B) b) ∧
    (min (ffr B k (lsw B) b).1 (fU B (lsw B) - ((ffr B k (lsw B) b).1 + 1)) +
        (fV B (lsw B) - ((ffr B k (lsw B) b).2 + 1)) ≤ 1 ∨
      (fU B (lsw B) - ((ffr B k (lsw B) b).1 + 1) + (ffr B k (lsw B) b).2 ≤ 1 ∧ 8 ≤ fU B (lsw B))) := by
  obtain ⟨x0, y0, w, h⟩ := B
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  obtain ⟨k1, k2⟩ := k
  obtain ⟨c1, c2⟩ := kb
  obtain ⟨hma, hka⟩ := hka
  obtain ⟨hmb, hkb⟩ := hkb
  simp only [Box.mem, ShapeOK, LongOpp] at hma hmb hka hkb hns h3 hw hh
  by_cases hs : h < w
  · have hsw : lsw ⟨x0, y0, w, h⟩ = true := by simp [lsw, hs]
    rw [hsw]
    cases k1 <;> cases k2 <;> cases c1 <;> cases c2 <;>
      simp only [ffr, fU, fV, boxO, Box.mem, cond, Bool.false_eq_true, ↓reduceIte, ne_eq,
        Prod.mk.injEq, Bool.true_eq_false, not_true_eq_false, not_false_eq_true, and_false,
        and_true, or_false, false_or] at hka hkb hne h3 ⊢ <;> omega
  · have hsw : lsw ⟨x0, y0, w, h⟩ = false := by simp [lsw, hs]
    rw [hsw]
    cases k1 <;> cases k2 <;> cases c1 <;> cases c2 <;>
      simp only [ffr, fU, fV, boxO, Box.mem, cond, Bool.false_eq_true, ↓reduceIte, ne_eq,
        Prod.mk.injEq, Bool.true_eq_false, not_true_eq_false, not_false_eq_true, and_false,
        and_true, or_false, false_or] at hka hkb hne h3 ⊢ <;> omega

theorem lcGo_complete : ∀ n (B : Box) (a b : Cell), B.w + B.h < n → InvLC B a b →
    (lcGo n B a b).isSome := by
  intro n
  induction n with
  | zero => intro B a b h; omega
  | succ n ih =>
    intro B a b hlt hinv
    unfold lcGo
    by_cases h1 : Inv1 B a b
    · simp [h1]
    simp only [h1, ↓reduceIte]
    obtain ⟨hw, hh, hc, ka, kb, hne, hka, hkb, h3⟩ := hinv
    have hns : ¬ ShapeOK B := fun hs => h1 ⟨hs, hc, ka, kb, hne, hka, hkb⟩
    simp only [hns, ↓reduceIte]
    have h3' : 8 ≤ min B.w B.h ∨ LongOpp B ka kb := by
      rcases h3 with h | h
      · exact absurd h hns
      · exact h
    obtain ⟨k, hk, hk'⟩ := nearK_complete ⟨ka, hka⟩
    obtain ⟨k2, hk2, -⟩ := nearK_complete ⟨kb, hkb⟩
    have hkk : k = ka := nearC_unique hw hh hk' hka
    subst hkk
    rw [hk, hk2]
    simp only
    obtain ⟨g1, g2, g3, g4, g5⟩ := lc_frame hw hh hns hka hkb hne h3'
    have hUV : fU B (lsw B) + fV B (lsw B) = B.w + B.h := by
      unfold fU fV; split_ifs <;> omega
    refine map_isSome (lcCan_some (fun B' a' b' hl hi => ih B' a' b' (by omega) hi) g1 g2 g3 g4 g5
      (compat_ffr k (lsw B) hka.1 hkb.1 hc))

end StGilbert.Long
