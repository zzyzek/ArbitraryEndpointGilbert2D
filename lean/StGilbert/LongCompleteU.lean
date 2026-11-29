/-
SPDX-License-Identifier: CC0-1.0
Dedicated to the public domain under CC0 1.0 Universal.
-/
import StGilbert.LongCompleteT

/-!
# Long boxes: completeness for both ends interior (bands, dispatcher)
-/

namespace StGilbert.Long

open StGilbert.Two

/-- Row of the middle band for height `H`. -/
def bmA0 (U V l h H : ℕ) : ℕ := clampN (l - (H - (h - l + 1)) / 2) (max 8 ((U + 2) / 3)) (V - 4 - H)

set_option maxHeartbeats 1000000 in
/-- The band above a part below (`s` left of `t`), with height `H0 + H0 % 2`,
row made even when `U` is odd, first column choices. -/
theorem bandMid_some {n U V : ℕ} {s t : Cell} (hn : U + V < n) (hU : 20 ≤ U)
    (hs : (boxO U V).mem s) (ht : (boxO U V).mem t) (hc : Compat (boxO U V) s t) (hst : s.1 < t.1)
    {H a cw c1 c2 : ℕ} (hl : max 8 ((U + 2) / 3) < min s.2 t.2)
    (hH : H = max 4 (max (max s.2 t.2 - min s.2 t.2 + 1) (U / 3)) +
      max 4 (max (max s.2 t.2 - min s.2 t.2 + 1) (U / 3)) % 2)
    (ha : a = bmA0 U V (min s.2 t.2) (max s.2 t.2) H +
      (if U % 2 = 1 then bmA0 U V (min s.2 t.2) (max s.2 t.2) H % 2 else 0))
    (hrows : a ≤ min s.2 t.2 ∧ max s.2 t.2 < a + H ∧ a + H + abL U ≤ V)
    (hcw : cw = max 4 ((H + 2) / 3))
    (hc1 : c1 = max (max (s.1 + 1) cw) (min (U / 3) (t.1 - cw)))
    (hc2 : c2 = min (min t.1 (U - cw)) (max (U - U / 3) (c1 + cw)))
    (hfit : c1 + cw ≤ c2 ∧ c2 ≤ t.1 ∧ ShapeOK ⟨0, a, c1, H⟩ ∧ ShapeOK ⟨c1, a, c2 - c1, H⟩ ∧
      ShapeOK ⟨c2, a, U - c2, H⟩)
    (hA : ShapeOK ⟨0, a + H, U, V - (a + H)⟩ ∨ 20 ≤ V - (a + H)) :
    (bandCan n U V s t).isSome := by
  have hl' : ¬ min s.2 t.2 ≤ max 8 ((U + 2) / 3) := by omega
  unfold bandCan
  simp only [hl', ↓reduceIte]
  have hHe : H % 2 = 0 := by omega
  have hH4 : 4 ≤ H := by omega
  have ha8 : max 8 ((U + 2) / 3) ≤ a := by
    have : max 8 ((U + 2) / 3) ≤ bmA0 U V (min s.2 t.2) (max s.2 t.2) H := by unfold bmA0 clampN; omega
    rw [ha]; split_ifs <;> omega
  have hae : U % 2 = 1 → a % 2 = 0 := by
    intro hU1; rw [ha]; simp only [hU1, ↓reduceIte]; omega
  rw [List.findSome?_isSome_iff]
  refine ⟨max 4 (max (max s.2 t.2 - min s.2 t.2 + 1) (U / 3)) % 2, by simp; omega, ?_⟩
  rw [List.findSome?_isSome_iff]
  refine ⟨if U % 2 = 1 then bmA0 U V (min s.2 t.2) (max s.2 t.2) H % 2 else 0,
    by split_ifs <;> simp; omega, ?_⟩
  rw [← hH]
  have ea : clampN (min s.2 t.2 - (H - (max s.2 t.2 - min s.2 t.2 + 1)) / 2) (max 8 ((U + 2) / 3)) (V - 4 - H) +
      (if U % 2 = 1 then bmA0 U V (min s.2 t.2) (max s.2 t.2) H % 2 else 0) = a := by
    rw [ha]; rfl
  rw [ea]
  clear ea ha hH
  refine ite_none_isSome ?_ ?_
  · intro hb
    rcases hb with ⟨h0, -⟩ | h | h | h
    · omega
    · omega
    · omega
    · omega
  rw [← hcw]
  have hcw4 : 4 ≤ cw ∧ cw ≤ U := by rw [hcw]; omega
  clear hcw
  rw [List.findSome?_isSome_iff]
  refine ⟨0, by simp, ?_⟩
  rw [List.findSome?_isSome_iff]
  refine ⟨0, by simp, ?_⟩
  simp only [Nat.add_zero, Nat.sub_zero]
  rw [← hc1]
  have ha0 : a ≠ 0 := by omega
  simp only [ha0, ↓reduceIte]
  rw [← hc2]
  have hc1' : s.1 < c1 ∧ 4 ≤ c1 := by rw [hc1]; omega
  have hc2' : c2 + 4 ≤ U := by rw [hc2]; omega
  clear hc1 hc2
  obtain ⟨f1, f2, f3, f4, f5⟩ := hfit
  refine ite_none_isSome ?_ ?_
  · simp only [f3, f4, f5, not_true_eq_false, or_false]; omega
  simp only [boxO, Box.mem] at hs ht
  exact bandMidPieces_some hn hU hs ht hc hH4 hHe ha8 hae (by have := abL_facts U; omega) ⟨by omega, by omega⟩
    ⟨by omega, by omega⟩ hc1'.1 (by omega) f2 hc2' hc1'.2 f3 f4 f5 hA

/-! ## Coverage arithmetic -/

/-- Without an allowed cut the ends are at most one row apart, or the higher
one is at most `abL U` rows up, or the lower one at most `abL U` rows down. -/
theorem nosplit_gen {U V l h : ℕ} (hU : 20 ≤ U) (hV : 9 * U < 4 * V) (hh : h < V)
    (hns : ¬ ∃ m ∈ [clampN (V / 2) (l + 1) h, clampN (V / 2) (l + 1) h + 1, clampN (V / 2) (l + 1) h - 1],
      l < m ∧ m ≤ h ∧ abL U ≤ m ∧ abL U ≤ V - m ∧ (U % 2 = 1 → m % 2 = 0)) :
    h ≤ l + 1 ∨ h ≤ abL U ∨ V - 1 - l ≤ abL U := by
  by_contra hc
  apply hns
  unfold abL at hc ⊢
  unfold clampN
  simp only [List.mem_cons, List.mem_nil_iff, or_false, exists_eq_or_imp, exists_eq_left]
  omega

set_option maxHeartbeats 4000000 in
/-- Margins of the ring above a corner job when the ring on the bottom side
does not fit (numbers only). -/
theorem ringP_nums {U V l h ws H0 dh H a1 a2 da a : ℕ} (hU : 20 ≤ U) (hV : 9 * U < 4 * V)
    (hlh : l ≤ h) (hfr : l + h + 1 ≤ V) (hns : h ≤ l + 1 ∨ h ≤ abL U) (hwse : ws % 2 = 0)
    (hws4 : 4 ≤ ws) (hwsU : ws ≤ U / 2 + 1)
    (hO0 : ¬ ((U % 2 = 1 → max (h + 1) (U - ws) % 2 = 0) ∧ h + 2 ≤ max (h + 1) (U - ws) ∧
      max (h + 1) (U - ws) ≤ 3 * (U - ws) ∧ max (h + 1) (U - ws) + abL U ≤ V))
    (hO1 : ¬ ((U % 2 = 1 → (max (h + 1) (U - ws) + 1) % 2 = 0) ∧ h + 2 ≤ max (h + 1) (U - ws) + 1 ∧
      max (h + 1) (U - ws) + 1 ≤ 3 * (U - ws) ∧ max (h + 1) (U - ws) + 1 + abL U ≤ V))
    (hH0 : H0 = max (h - l + 2) (U - ws)) (hdh : dh = if U % 2 = 1 then H0 % 2 else 0)
    (hH : H = H0 + dh) (ha1 : a1 = clampN (l - (H - (h - l + 1)) / 2) 8 (V - 4 - H))
    (ha2 : a2 = if l ≤ a1 ∧ 9 ≤ l then l - 1 else a1)
    (hda : da = if U % 2 = 1 then a2 % 2 else 0) (ha : a = a2 - da) :
    dh ≤ 1 ∧ da ≤ 1 ∧ (U % 2 = 1 → H % 2 = 0) ∧ (U % 2 = 1 → a % 2 = 0) ∧ H ≤ 3 * (U - ws) ∧
      max 8 (U / 6) ≤ a ∧ a + 1 ≤ l ∧ h + 2 ≤ a + H ∧ a + H + abL U ≤ V ∧
      (U - ws ≤ 3 * (V - a - H) ∨ 8 ≤ V - a - H) := by
  unfold abL at hns hO0 hO1 ⊢
  unfold clampN at ha1
  have hW : h + 1 ≥ U - ws ∧ h ≤ l + 1 := by omega
  subst hH0
  split_ifs at hdh ha2 hda <;> omega

set_option maxHeartbeats 4000000 in
/-- The band touching the bottom fits when no ring fits (numbers only;
`xL < xR` are the columns of the ends). -/
theorem bandLow_nums {U V l h xL xR : ℕ} (hU : 20 ≤ U) (hV : 9 * U < 4 * V) (hlh : l ≤ h)
    (hns : h ≤ l + 1 ∨ h ≤ abL U) (hl : l ≤ max 8 ((U + 2) / 3))
    (hx : xL < xR) (hxR : xR < U) (hxL : xL ≤ max 4 (U / 4) + 2) (hxR2 : U ≤ xR + 3 + max 4 (U / 4)) :
    max 4 ((max 4 (max (h + 1) (U / 3)) + max 4 (max (h + 1) (U / 3)) % 2 + 2) / 3) ≤ xR ∧
    xL + 1 + max 4 ((max 4 (max (h + 1) (U / 3)) + max 4 (max (h + 1) (U / 3)) % 2 + 2) / 3) ≤ U ∧
    max 4 (max (h + 1) (U / 3)) + max 4 (max (h + 1) (U / 3)) % 2 + abL U ≤ V ∧
    max 4 (max (h + 1) (U / 3)) + max 4 (max (h + 1) (U / 3)) % 2 ≤ U := by
  unfold abL at hns ⊢
  generalize hH0 : max 4 (max (h + 1) (U / 3)) = H0
  have h1 : H0 ≤ U / 3 + 4 := by omega
  have h2 : U / 3 ≤ H0 := by omega
  omega

set_option maxHeartbeats 4000000 in
/-- The band above a part below fits when no ring fits (numbers only). -/
theorem bandMid_nums {U V l h xL xR H0 H a0 a cw c1 c2 : ℕ} (hU : 20 ≤ U) (hV : 9 * U < 4 * V)
    (hlh : l ≤ h) (hfr : l + h + 1 ≤ V) (hns : h ≤ l + 1 ∨ h ≤ abL U) (hl : max 8 ((U + 2) / 3) < l)
    (hx : xL < xR) (hxR : xR < U) (hxL : xL ≤ max 4 (U / 4) + 2) (hxR2 : U ≤ xR + 3 + max 4 (U / 4))
    (hH0 : H0 = max 4 (max (h - l + 1) (U / 3))) (hH : H = H0 + H0 % 2)
    (ha0 : a0 = clampN (l - (H - (h - l + 1)) / 2) (max 8 ((U + 2) / 3)) (V - 4 - H))
    (ha : a = a0 + if U % 2 = 1 then a0 % 2 else 0) (hcw : cw = max 4 ((H + 2) / 3))
    (hc1 : c1 = max (max (xL + 1) cw) (min (U / 3) (xR - cw)))
    (hc2 : c2 = min (min xR (U - cw)) (max (U - U / 3) (c1 + cw))) :
    (a ≤ l ∧ h < a + H ∧ a + H + abL U ≤ V) ∧
    (c1 + cw ≤ c2 ∧ c2 ≤ xR ∧ ShapeOK ⟨0, a, c1, H⟩ ∧ ShapeOK ⟨c1, a, c2 - c1, H⟩ ∧
      ShapeOK ⟨c2, a, U - c2, H⟩) ∧
    (ShapeOK ⟨0, a + H, U, V - (a + H)⟩ ∨ 20 ≤ V - (a + H)) := by
  unfold abL at hns ⊢
  unfold clampN at ha0
  have hhl : h ≤ l + 1 := by clear hc1 hc2 ha0 ha hcw hH hH0; omega
  have hT : 6 ≤ U / 3 ∧ 3 * (U / 3) ≤ U ∧ U ≤ 3 * (U / 3) + 2 := by clear hc1 hc2 ha0 ha hcw hH hH0 hns; omega
  have hQ : 4 * (U / 4) ≤ U ∧ U ≤ 4 * (U / 4) + 3 ∧ max 4 (U / 4) = U / 4 := by
    clear hc1 hc2 ha0 ha hcw hH hH0 hns hxL hxR2 hl; omega
  have hab : 8 ≤ max 8 ((U + 2) / 3) ∧ max 8 ((U + 2) / 3) ≤ U / 3 + 2 := by
    clear hc1 hc2 ha0 ha hcw hH hH0 hns hxL hxR2 hl; omega
  have hH0' : H0 = U / 3 := by rw [hH0]; clear hc1 hc2 ha0 ha hcw hH hH0 hns hxL hxR2; omega
  rw [hH0'] at hH
  rw [hQ.2.2] at hxL hxR2
  clear hH0 hH0' hns
  have har : a0 ≤ a ∧ a ≤ a0 + 1 := by split_ifs at ha <;> omega
  clear ha
  generalize U / 3 = T at *
  generalize U / 4 = Q at *
  generalize max 8 ((U + 2) / 3) = ab at *
  have hHr : H % 2 = 0 ∧ T ≤ H ∧ H ≤ T + 1 := by omega
  clear hH
  have hcwr : 4 ≤ cw ∧ cw ≤ T ∧ H ≤ 3 * cw := by clear hc1 hc2 ha0 har hxL hxR2 hl; omega
  have hc1r : c1 = max (xL + 1) T := by clear hc2 ha0 har; omega
  clear hc1
  have hc1b : T ≤ c1 ∧ c1 ≤ max (Q + 3) T ∧ c1 + cw ≤ xR := by clear hc2 ha0 har; omega
  have hc2b : c1 + cw ≤ c2 ∧ c2 ≤ xR ∧ cw ≤ U - c2 ∧ U - c2 ≤ max (Q + 3) T ∧ c2 ≤ U := by
    clear ha0 har hc1r; omega
  clear hc2 hc1r
  have hrows : a ≤ l ∧ h < a + H ∧ a + H + ab ≤ V ∧ U ≤ 3 * (V - (a + H)) ∧ 4 ≤ V - (a + H) := by
    clear hc1b hc2b hcwr hcw
    omega
  clear ha0 har
  have hQT : Q + 3 ≤ 3 * T := by omega
  refine ⟨⟨hrows.1, hrows.2.1, hrows.2.2.1⟩, ⟨hc2b.1, hc2b.2.1, ?_, ?_, ?_⟩, ?_⟩
  · unfold ShapeOK; dsimp only; omega
  · unfold ShapeOK; dsimp only; omega
  · unfold ShapeOK; dsimp only; omega
  · by_cases hD : 20 ≤ V - (a + H)
    · exact Or.inr hD
    · left; unfold ShapeOK; dsimp only; omega


/-! ## Ring or band in the frame with the ends nearer the bottom -/

/-- Not within distance 1 of a corner of the `U × V` box at the origin. -/
def Far (U V : ℕ) (p : Cell) : Prop :=
  2 ≤ p.1 + p.2 ∧ 2 ≤ (U - 1 - p.1) + p.2 ∧ 2 ≤ p.1 + (V - 1 - p.2) ∧
    2 ≤ (U - 1 - p.1) + (V - 1 - p.2)

theorem far_of {U V : ℕ} {p : Cell} (hp : (boxO U V).mem p) (h : ∀ k, ¬ NearC (boxO U V) k p) :
    Far U V p := by
  have h1 := h (false, false)
  have h2 := h (true, false)
  have h3 := h (false, true)
  have h4 := h (true, true)
  simp only [NearC, boxO, Box.mem, cond] at hp h1 h2 h3 h4
  unfold Far
  omega

/-- Column of the end nearest the strip of a ring, after mirroring the ends
to the left half when their column sum exceeds `U - 1`. -/
def rcG (U a b : ℕ) : ℕ := if U - 1 < a + b then U - 1 - min a b else max a b

/-- Without the ring condition the left end is within a quarter of the width
of the left side and the right end within a quarter of the right side. -/
theorem notring_facts {U a b : ℕ} (hU : 20 ≤ U) (hab : a < b) (hb : b < U)
    (h : ¬ rcG U a b + 3 + wsT U (rcG U a b) ≤ U) :
    a ≤ max 4 (U / 4) + 2 ∧ U ≤ b + 3 + max 4 (U / 4) := by
  have e2 := evenOf_facts (max 4 (U / 4))
  have hw : rcG U a b + 3 + evenOf (max 4 (U / 4)) > U := by
    unfold wsT at h
    split_ifs at h with h1
    · exact absurd h1 h
    · omega
  unfold rcG at hw
  split_ifs at hw <;> omega

/-- Same column: the ring condition holds. -/
theorem ring_samecol {U a : ℕ} (hU : 20 ≤ U) (ha : a < U) : rcG U a a + 3 + wsT U (rcG U a a) ≤ U := by
  have e1 := evenOf_facts (U / 2)
  have e2 := evenOf_facts (max 4 (U / 4))
  unfold wsT rcG
  split_ifs <;> omega

set_option maxHeartbeats 1000000 in
/-- The ring with both ends in a two-path box (ends nearer the bottom, the
strip on the right of both ends). -/
theorem ring_some {n U V : ℕ} {s t : Cell} (hn : U + V < n) (hU : 20 ≤ U) (hV : 9 * U < 4 * V)
    (hs : (boxO U V).mem s) (ht : (boxO U V).mem t) (hst : s ≠ t) (hc : Compat (boxO U V) s t)
    (fs : Far U V s) (ft : Far U V t) (hfr : min s.2 t.2 + max s.2 t.2 + 1 ≤ V)
    (hns : max s.2 t.2 ≤ min s.2 t.2 + 1 ∨ max s.2 t.2 ≤ abL U)
    (hg : max s.1 t.1 + 3 + wsT U (max s.1 t.1) ≤ U) :
    (ringCan n U V s t).isSome := by
  by_cases hO : ∃ dh ≤ 1, (U % 2 = 1 → (max (max s.2 t.2 + 1) (U - wsT U (max s.1 t.1)) + dh) % 2 = 0) ∧
      max s.2 t.2 + 2 ≤ max (max s.2 t.2 + 1) (U - wsT U (max s.1 t.1)) + dh ∧
      max (max s.2 t.2 + 1) (U - wsT U (max s.1 t.1)) + dh ≤ 3 * (U - wsT U (max s.1 t.1)) ∧
      max (max s.2 t.2 + 1) (U - wsT U (max s.1 t.1)) + dh + abL U ≤ V
  · obtain ⟨dh, hdh, h1, h2, h3, h4⟩ := hO
    exact ringCanO_some hn hU hs ht hst hc fs.1 ft.1 hg hdh h1 h2 h3 h4
  have hO0 : ¬ ((U % 2 = 1 → max (max s.2 t.2 + 1) (U - wsT U (max s.1 t.1)) % 2 = 0) ∧
      max s.2 t.2 + 2 ≤ max (max s.2 t.2 + 1) (U - wsT U (max s.1 t.1)) ∧
      max (max s.2 t.2 + 1) (U - wsT U (max s.1 t.1)) ≤ 3 * (U - wsT U (max s.1 t.1)) ∧
      max (max s.2 t.2 + 1) (U - wsT U (max s.1 t.1)) + abL U ≤ V) := by
    intro h; exact hO ⟨0, Nat.zero_le _, h⟩
  have hO1 : ¬ ((U % 2 = 1 → (max (max s.2 t.2 + 1) (U - wsT U (max s.1 t.1)) + 1) % 2 = 0) ∧
      max s.2 t.2 + 2 ≤ max (max s.2 t.2 + 1) (U - wsT U (max s.1 t.1)) + 1 ∧
      max (max s.2 t.2 + 1) (U - wsT U (max s.1 t.1)) + 1 ≤ 3 * (U - wsT U (max s.1 t.1)) ∧
      max (max s.2 t.2 + 1) (U - wsT U (max s.1 t.1)) + 1 + abL U ≤ V) := by
    intro h; exact hO ⟨1, le_refl _, h⟩
  obtain ⟨-, wse, wsc⟩ := wsT_facts U (max s.1 t.1)
  have e1 := evenOf_facts (U / 2)
  have e2 := evenOf_facts (max 4 (U / 4))
  have hws : 4 ≤ wsT U (max s.1 t.1) ∧ wsT U (max s.1 t.1) ≤ U / 2 + 1 := by omega
  clear wsc e1 e2
  have N := ringP_nums (l := min s.2 t.2) (h := max s.2 t.2) (ws := wsT U (max s.1 t.1)) hU hV
    (by omega) hfr hns wse hws.1 hws.2 hO0 hO1 rfl rfl rfl rfl rfl rfl rfl
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10⟩ := N
  exact ringCanP_some hn hU hs ht hst hc hg n1 n2 rfl rfl n3 n4 ⟨n5, n6, by omega, by omega, n9⟩
    ⟨n7, n8⟩ n10

set_option maxHeartbeats 1000000 in
/-- The band (ends nearer the bottom, `s` left of `t`, no ring). -/
theorem band_some {n U V : ℕ} {s t : Cell} (hn : U + V < n) (hU : 20 ≤ U) (hV : 9 * U < 4 * V)
    (hs : (boxO U V).mem s) (ht : (boxO U V).mem t) (hc : Compat (boxO U V) s t) (hst : s.1 < t.1)
    (hfr : min s.2 t.2 + max s.2 t.2 + 1 ≤ V)
    (hns : max s.2 t.2 ≤ min s.2 t.2 + 1 ∨ max s.2 t.2 ≤ abL U)
    (hxL : s.1 ≤ max 4 (U / 4) + 2) (hxR : U ≤ t.1 + 3 + max 4 (U / 4)) :
    (bandCan n U V s t).isSome := by
  have ht' := ht
  simp only [boxO, Box.mem] at ht'
  by_cases hl : min s.2 t.2 ≤ max 8 ((U + 2) / 3)
  · obtain ⟨b1, b2, b3, b4⟩ := bandLow_nums (l := min s.2 t.2) (h := max s.2 t.2) hU hV (by omega) hns hl
      hst (by omega) hxL hxR
    exact bandLow_some hn hU hs ht hc hst hl b1 b2 b3 b4
  · obtain ⟨r, f, A⟩ := bandMid_nums (l := min s.2 t.2) (h := max s.2 t.2) hU hV (by omega) hfr hns
      (by omega) hst (by omega) hxL hxR rfl rfl rfl rfl rfl rfl rfl
    exact bandMid_some hn hU hs ht hc hst (by omega) rfl rfl r rfl rfl rfl f A

set_option maxHeartbeats 1000000 in
/-- Ring or band for two ends nearer the bottom (no allowed cut). -/
theorem rest_some {n U V : ℕ} {f1 f2 : Cell} (hn : U + V < n) (hU : 20 ≤ U) (hV : 9 * U < 4 * V)
    (hs : (boxO U V).mem f1) (ht : (boxO U V).mem f2) (hst : f1 ≠ f2) (hc : Compat (boxO U V) f1 f2)
    (fs : Far U V f1) (ft : Far U V f2) (hfr : min f1.2 f2.2 + max f1.2 f2.2 + 1 ≤ V)
    (hns : max f1.2 f2.2 ≤ min f1.2 f2.2 + 1 ∨ max f1.2 f2.2 ≤ abL U) :
    (if f1.1 < f2.1 then bandCan n U V f1 f2
      else if f2.1 < f1.1 then (bandCan n U V f2 f1).map List.reverse else none).isSome ∨
    ([false, true].findSome? fun sd =>
      if sd then (ringCan n U V (ffr (boxO U V) (true, false) false f1)
        (ffr (boxO U V) (true, false) false f2)).map (List.map (ffr (boxO U V) (true, false) false))
      else ringCan n U V f1 f2).isSome := by
  obtain ⟨x1, y1⟩ := f1
  obtain ⟨x2, y2⟩ := f2
  have hs' := hs
  have ht' := ht
  simp only [boxO, Box.mem] at hs' ht'
  dsimp only at hfr hns hs' ht' ⊢
  by_cases hr : rcG U (min x1 x2) (max x1 x2) + 3 + wsT U (rcG U (min x1 x2) (max x1 x2)) ≤ U
  · right
    rw [List.findSome?_isSome_iff]
    by_cases hm : U - 1 < x1 + x2
    · refine ⟨true, by simp, ?_⟩
      simp only [↓reduceIte]
      refine map_isSome ?_
      have hne := ffr_ne (k := (true, false)) (sw := false) hs ht hst
      have hcc := compat_frame (kx := true) (ky := false) (by omega) (by omega) hc
      rw [ffr_o, ffr_o] at hne hcc ⊢
      simp only [Bool.cond_true, Bool.cond_false] at hne hcc ⊢
      have e : max (U - (x1 + 1)) (U - (x2 + 1)) = rcG U (min x1 x2) (max x1 x2) := by
        unfold rcG; split_ifs <;> omega
      unfold Far at fs ft
      dsimp only at fs ft
      refine ring_some hn hU hV (by simp only [boxO, Box.mem]; omega) (by simp only [boxO, Box.mem]; omega)
        hne hcc (by unfold Far; dsimp only; omega) (by unfold Far; dsimp only; omega) hfr hns ?_
      dsimp only
      rw [e]; exact hr
    · refine ⟨false, by simp, ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte]
      have e : max x1 x2 = rcG U (min x1 x2) (max x1 x2) := by
        unfold rcG; split_ifs <;> omega
      refine ring_some hn hU hV hs ht hst hc fs ft hfr hns ?_
      dsimp only
      rw [e]; exact hr
  · left
    rcases lt_trichotomy x1 x2 with h12 | h12 | h12
    · simp only [h12, ↓reduceIte]
      rw [min_eq_left h12.le, max_eq_right h12.le] at hr
      obtain ⟨n1, n2⟩ := notring_facts hU h12 (by omega) hr
      exact band_some hn hU hV hs ht hc h12 hfr hns n1 n2
    · exfalso
      apply hr
      rw [h12, min_self, max_self]
      exact ring_samecol hU (by omega)
    · have h21 : ¬ x1 < x2 := by omega
      simp only [h21, h12, ↓reduceIte]
      rw [min_eq_right h12.le, max_eq_left h12.le] at hr
      obtain ⟨n1, n2⟩ := notring_facts hU h12 (by omega) hr
      exact map_isSome (band_some hn hU hV ht hs (compat_symm hc) h12 (by dsimp only; omega)
        (by dsimp only; omega) n1 n2)

/-- The long split when a cut row is allowed (`s` the lower end). -/
theorem split_some {n U V : ℕ} {s t : Cell} (hn : U + V < n) (hU : 20 ≤ U)
    (hs : (boxO U V).mem s) (ht : (boxO U V).mem t) (hc : Compat (boxO U V) s t) (hle : s.2 ≤ t.2)
    (hm : ∃ m ∈ [clampN (V / 2) (s.2 + 1) t.2, clampN (V / 2) (s.2 + 1) t.2 + 1,
      clampN (V / 2) (s.2 + 1) t.2 - 1], s.2 < m ∧ m ≤ t.2 ∧ abL U ≤ m ∧ abL U ≤ V - m ∧
      (U % 2 = 1 → m % 2 = 0)) :
    (ltSplit n U V s t).isSome := by
  have hlt : s.2 < t.2 := by obtain ⟨m, -, h1, h2, -⟩ := hm; omega
  unfold ltSplit
  simp only [hle, ↓reduceIte]
  exact map_isSome (splitCore_some hn hU hs ht hlt hc hm)

/-- The long split when a cut row is allowed (`t` the lower end). -/
theorem split_some' {n U V : ℕ} {s t : Cell} (hn : U + V < n) (hU : 20 ≤ U)
    (hs : (boxO U V).mem s) (ht : (boxO U V).mem t) (hc : Compat (boxO U V) s t) (hle : ¬ s.2 ≤ t.2)
    (hm : ∃ m ∈ [clampN (V / 2) (t.2 + 1) s.2, clampN (V / 2) (t.2 + 1) s.2 + 1,
      clampN (V / 2) (t.2 + 1) s.2 - 1], t.2 < m ∧ m ≤ s.2 ∧ abL U ≤ m ∧ abL U ≤ V - m ∧
      (U % 2 = 1 → m % 2 = 0)) :
    (ltSplit n U V s t).isSome := by
  have hlt : t.2 < s.2 := by omega
  unfold ltSplit
  simp only [hle, ↓reduceIte]
  exact map_isSome (splitCore_some hn hU ht hs hlt (compat_symm hc) hm)

/-- A cut, or the row facts without one. -/
theorem split_or {n U V : ℕ} {s t : Cell} (hn : U + V < n) (hU : 20 ≤ U) (hV : 9 * U < 4 * V)
    (hs : (boxO U V).mem s) (ht : (boxO U V).mem t) (hc : Compat (boxO U V) s t) :
    (ltSplit n U V s t).isSome ∨
      (max s.2 t.2 ≤ min s.2 t.2 + 1 ∨ max s.2 t.2 ≤ abL U ∨ V - 1 - min s.2 t.2 ≤ abL U) := by
  have hs' := hs
  have ht' := ht
  simp only [boxO, Box.mem] at hs' ht'
  by_cases hle : s.2 ≤ t.2
  · by_cases hm : ∃ m ∈ [clampN (V / 2) (s.2 + 1) t.2, clampN (V / 2) (s.2 + 1) t.2 + 1,
        clampN (V / 2) (s.2 + 1) t.2 - 1], s.2 < m ∧ m ≤ t.2 ∧ abL U ≤ m ∧ abL U ≤ V - m ∧
        (U % 2 = 1 → m % 2 = 0)
    · exact Or.inl (split_some hn hU hs ht hc hle hm)
    · right
      have := nosplit_gen hU hV (by omega) hm
      omega
  · by_cases hm : ∃ m ∈ [clampN (V / 2) (t.2 + 1) s.2, clampN (V / 2) (t.2 + 1) s.2 + 1,
        clampN (V / 2) (t.2 + 1) s.2 - 1], t.2 < m ∧ m ≤ s.2 ∧ abL U ≤ m ∧ abL U ≤ V - m ∧
        (U % 2 = 1 → m % 2 = 0)
    · exact Or.inl (split_some' hn hU hs ht hc hle hm)
    · right
      have := nosplit_gen hU hV (by omega) hm
      omega

set_option maxHeartbeats 1000000 in
/-- **Both ends interior on a long box**: short side at least 20, aspect
above 9/4 (long side vertical), two distinct colour-compatible ends, neither
within distance 1 of a corner. -/
theorem ltCan_some {n U V : ℕ} {s t : Cell} (hn : U + V < n) (hU : 20 ≤ U) (hV : 9 * U < 4 * V)
    (hs : (boxO U V).mem s) (ht : (boxO U V).mem t) (hst : s ≠ t) (hc : Compat (boxO U V) s t)
    (fs : ∀ k, ¬ NearC (boxO U V) k s) (ft : ∀ k, ¬ NearC (boxO U V) k t) :
    (ltCan n U V s t).isSome := by
  have Fs := far_of hs fs
  have Ft := far_of ht ft
  have key := split_or (n := n) hn hU hV hs ht hc
  unfold ltCan
  simp only [hs, ht, and_self, not_true_eq_false, ↓reduceIte]
  refine orElse_isSome ?_
  rcases key with hsp | hns
  · exact Or.inl hsp
  right
  rw [List.findSome?_isSome_iff]
  obtain ⟨sx, sy⟩ := s
  obtain ⟨tx, ty⟩ := t
  have hs' := hs
  have ht' := ht
  simp only [boxO, Box.mem] at hs' ht'
  dsimp only at hns
  by_cases hfl : min sy ty + max sy ty + 1 ≤ V
  · refine ⟨false, by simp, ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine orElse_isSome ?_
    rcases rest_some (n := n) hn hU hV hs ht hst hc Fs Ft hfl (by dsimp only; omega) with R | R
    · exact Or.inl (map_isSome R)
    · exact Or.inr (map_isSome R)
  · refine ⟨true, by simp, ?_⟩
    simp only [↓reduceIte]
    refine orElse_isSome ?_
    have hne := ffr_ne (k := (false, true)) (sw := false) hs ht hst
    have hcc := compat_frame (kx := false) (ky := true) (by omega) (by omega) hc
    have e1 : ffr (boxO U V) (false, true) false (sx, sy) = (sx, V - (sy + 1)) := by
      rw [ffr_o]; rfl
    have e2 : ffr (boxO U V) (false, true) false (tx, ty) = (tx, V - (ty + 1)) := by
      rw [ffr_o]; rfl
    unfold Far at Fs Ft
    dsimp only at Fs Ft
    have R := rest_some (n := n) (f1 := ffr (boxO U V) (false, true) false (sx, sy))
      (f2 := ffr (boxO U V) (false, true) false (tx, ty)) hn hU hV
      (by rw [e1]; simp only [boxO, Box.mem]; omega) (by rw [e2]; simp only [boxO, Box.mem]; omega)
      hne hcc (by rw [e1]; unfold Far; dsimp only; omega) (by rw [e2]; unfold Far; dsimp only; omega)
      (by rw [e1, e2]; dsimp only; omega) (by rw [e1, e2]; dsimp only; omega)
    rcases R with R | R
    · exact Or.inl (map_isSome R)
    · exact Or.inr (map_isSome R)

/-! ## Any box -/

set_option maxHeartbeats 4000000 in
/-- The canonical copy of a long box has the long side vertical, and an end
away from the corners stays away from them. -/
theorem lt_frame {B : Box} {p : Cell} (hU : 20 ≤ min B.w B.h) (hV : 9 * min B.w B.h < 4 * max B.w B.h)
    (hp : B.mem p) (fp : ∀ k, ¬ NearC B k p) :
    20 ≤ fU B (lsw B) ∧ 9 * fU B (lsw B) < 4 * fV B (lsw B) ∧
    (boxO (fU B (lsw B)) (fV B (lsw B))).mem (ffr B (false, false) (lsw B) p) ∧
    ∀ k, ¬ NearC (boxO (fU B (lsw B)) (fV B (lsw B))) k (ffr B (false, false) (lsw B) p) := by
  have h1 := fp (false, false)
  have h2 := fp (true, false)
  have h3 := fp (false, true)
  have h4 := fp (true, true)
  obtain ⟨x0, y0, w, h⟩ := B
  obtain ⟨p1, p2⟩ := p
  simp only [NearC, Box.mem, cond] at hp h1 h2 h3 h4
  dsimp only at hU hV
  by_cases hs : h < w
  · have hsw : lsw ⟨x0, y0, w, h⟩ = true := by simp [lsw, hs]
    rw [hsw]
    refine ⟨by simp only [fU, ↓reduceIte]; omega, by simp only [fU, fV, ↓reduceIte]; omega,
      by simp only [ffr, fU, fV, boxO, Box.mem, cond, ↓reduceIte]; omega, ?_⟩
    rintro ⟨k1, k2⟩ hk
    cases k1 <;> cases k2 <;> simp only [NearC, ffr, fU, fV, boxO, Box.mem, cond, ↓reduceIte] at hk <;>
      omega
  · have hsw : lsw ⟨x0, y0, w, h⟩ = false := by simp [lsw, hs]
    rw [hsw]
    refine ⟨by simp only [fU, Bool.false_eq_true, ↓reduceIte]; omega,
      by simp only [fU, fV, Bool.false_eq_true, ↓reduceIte]; omega,
      by simp only [ffr, fU, fV, boxO, Box.mem, cond, Bool.false_eq_true, ↓reduceIte]; omega, ?_⟩
    rintro ⟨k1, k2⟩ hk
    cases k1 <;> cases k2 <;>
      simp only [NearC, ffr, fU, fV, boxO, Box.mem, cond, Bool.false_eq_true, ↓reduceIte] at hk <;> omega

/-- Both ends interior on any long box. -/
theorem ltGo_complete {B : Box} {s t : Cell} (hU : 20 ≤ min B.w B.h)
    (hV : 9 * min B.w B.h < 4 * max B.w B.h) (hs : B.mem s) (ht : B.mem t) (hst : s ≠ t)
    (hc : Compat B s t) (fs : ∀ k, ¬ NearC B k s) (ft : ∀ k, ¬ NearC B k t) : (ltGo B s t).isSome := by
  unfold ltGo
  simp only [hs, ht, and_self, not_true_eq_false, ↓reduceIte]
  obtain ⟨u1, v1, m1, n1⟩ := lt_frame hU hV hs fs
  obtain ⟨-, -, m2, n2⟩ := lt_frame hU hV ht ft
  have hUV : fU B (lsw B) + fV B (lsw B) = B.w + B.h := by unfold fU fV; split_ifs <;> omega
  refine map_isSome (ltCan_some (by omega) u1 v1 m1 m2 ?_ (compat_ffr _ _ hs ht hc) n1 n2)
  intro e
  have := congrArg (fto B (false, false) (lsw B)) e
  rw [fto_ffr hs, fto_ffr ht] at this
  exact hst this

/-- **Long boxes never fall back**: short side at least 20, aspect above
9/4, two distinct colour-compatible ends anywhere. -/
theorem longPath_complete {B : Box} {s t : Cell} (hU : 20 ≤ min B.w B.h)
    (hV : 9 * min B.w B.h < 4 * max B.w B.h) (hs : B.mem s) (ht : B.mem t) (hst : s ≠ t)
    (hc : Compat B s t) : (longPath B s t).isSome := by
  unfold longPath
  split_ifs with h1 h2
  · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 h1
    exact lsGo_complete _ B s t (by omega)
      ⟨by omega, by omega, ht, fun e => hst e.symm, hc, ⟨k, nearK_spec hk⟩, Or.inr hU⟩
  · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 h2
    exact map_isSome (lsGo_complete _ B t s (by omega)
      ⟨by omega, by omega, hs, hst, compat_symm hc, ⟨k, nearK_spec hk⟩, Or.inr hU⟩)
  · have far : ∀ p, ¬ (nearK B p).isSome → ∀ k, ¬ NearC B k p := by
      intro p hp k hk
      obtain ⟨k', hk', -⟩ := nearK_complete ⟨k, hk⟩
      exact hp (by rw [hk']; rfl)
    exact ltGo_complete hU hV hs ht hst hc (far s h1) (far t h2)

end StGilbert.Long
