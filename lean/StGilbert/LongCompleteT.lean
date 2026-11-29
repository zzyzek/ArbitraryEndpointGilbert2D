/-
SPDX-License-Identifier: CC0-1.0
Dedicated to the public domain under CC0 1.0 Universal.
-/
import StGilbert.LongCompleteS

/-!
# Long boxes: completeness for both ends interior

The long split succeeds when a cut in its list leaves at least
`ab = max 8 ⌈U/3⌉` rows on each side, even when `U` is odd
(`ltSplit_some`).
-/

namespace StGilbert.Long

open StGilbert.Two

set_option maxHeartbeats 2000000 in
theorem splitCore_some {n U V : ℕ} {lo hi : Cell} (hn : U + V < n) (hU : 20 ≤ U)
    (hlo : (boxO U V).mem lo) (hhi : (boxO U V).mem hi) (hlh : lo.2 < hi.2)
    (hc : Compat (boxO U V) lo hi)
    (hm : ∃ m ∈ [clampN (V / 2) (lo.2 + 1) hi.2, clampN (V / 2) (lo.2 + 1) hi.2 + 1,
      clampN (V / 2) (lo.2 + 1) hi.2 - 1], lo.2 < m ∧ m ≤ hi.2 ∧ abL U ≤ m ∧ abL U ≤ V - m ∧
      (U % 2 = 1 → m % 2 = 0)) :
    ([clampN (V / 2) (lo.2 + 1) hi.2, clampN (V / 2) (lo.2 + 1) hi.2 + 1,
        clampN (V / 2) (lo.2 + 1) hi.2 - 1].findSome? fun m =>
      if lo.2 < m ∧ m ≤ hi.2 ∧ abL U ≤ m ∧ abL U ≤ V - m then
        [0, U - 2].findSome? fun jx =>
          (lsGo n ⟨0, 0, U, m⟩ (pickC (jx, m - 1) (jx + 1, m - 1) (needC ⟨0, 0, U, m⟩ lo)) lo).bind
            fun P1 => (lsGo n ⟨0, m, U, V - m⟩
              ((pickC (jx, m - 1) (jx + 1, m - 1) (needC ⟨0, 0, U, m⟩ lo)).1, m) hi).map
                fun P2 => P1.reverse ++ P2
      else none).isSome := by
  obtain ⟨m, hmm, h1, h2, h3, h4, h5⟩ := hm
  rw [List.findSome?_isSome_iff]
  refine ⟨m, hmm, ?_⟩
  have hc1 : lo.2 < m ∧ m ≤ hi.2 ∧ abL U ≤ m ∧ abL U ≤ V - m := ⟨h1, h2, h3, h4⟩
  simp only [hc1, and_self, ↓reduceIte]
  clear hc1
  unfold abL at h3 h4
  -- junction side: left, or right when hi is at the cut next to the left side
  have hjx : ∃ jx ∈ [0, U - 2], (jx = 0 ∨ jx = U - 2) ∧ (hi.2 = m → hi.1 ≤ 1 → jx = U - 2) ∧
      (jx = U - 2 → hi.1 ≤ 1) := by
    by_cases h : hi.2 = m ∧ hi.1 ≤ 1
    · exact ⟨U - 2, by simp, Or.inr rfl, fun _ _ => rfl, fun _ => h.2⟩
    · exact ⟨0, by simp, Or.inl rfl, fun e1 e2 => absurd ⟨e1, e2⟩ h, fun e => by omega⟩
  obtain ⟨jx, hjxm, hjx1, hjx2, hjx3⟩ := hjx
  rw [List.findSome?_isSome_iff]
  refine ⟨jx, hjxm, ?_⟩
  have hLe : evenB (⟨0, 0, U, m⟩ : Box) := by
    unfold evenB; simp only
    rcases Nat.even_or_odd U with ⟨r, hr⟩ | ⟨r, hr⟩
    · have : U % 2 = 0 := by omega
      rw [Nat.mul_mod, this]; simp
    · have := h5 (by omega); rw [Nat.mul_mod, this]; simp
  generalize hj : pickC (jx, m - 1) (jx + 1, m - 1) (needC ⟨0, 0, U, m⟩ lo) = j
  have hjc : col j = 1 - col lo := by
    rw [← hj]; unfold needC; simp only [hLe, ↓reduceIte]
    exact col_pickC (by simp only [col]; omega) (by have := col_lt lo; omega)
  have hj2 : j.2 = m - 1 := by rw [← hj]; exact pickC_snd _ _ _ _
  have hj1 : j.1 = jx ∨ j.1 = jx + 1 := by rw [← hj]; unfold pickC; split_ifs <;> simp
  obtain ⟨c1, c2⟩ := hc
  obtain ⟨l1, l2⟩ := lo
  obtain ⟨g1, g2⟩ := hi
  obtain ⟨j1, j2⟩ := j
  simp only [boxO, Box.mem] at hlo hhi c1 c2
  simp only [col] at hjc hj2 hj1 c1 c2 hjx2 hjx3 h1 h2 ⊢
  have hodd : ¬ (U % 2 = 1 ∧ m % 2 = 1) := by
    intro h; unfold evenB at hLe; simp only at hLe; rw [Nat.mul_mod, h.1, h.2] at hLe; simp at hLe
  refine bind_isSome (lsGo_complete _ _ _ _ (by dsimp only; omega) ?_)
    (fun P1 _ => map_isSome (lsGo_complete _ _ _ _ (by dsimp only; omega) ?_))
  · -- the lower part, from the junction to lo
    refine ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only [Box.mem]; omega,
      by simp only [ne_eq, Prod.mk.injEq]; omega,
      ⟨fun h => absurd h hodd, fun _ => by simp only [col]; omega⟩,
      ⟨(decide (jx ≠ 0), true), by dsimp only [Box.mem]; omega, ?_⟩, ?_⟩
    · rcases hjx1 with rfl | rfl
      · simp only [ne_eq, not_true_eq_false, decide_false, cond]; omega
      · have : U - 2 ≠ 0 := by omega
        simp only [ne_eq, this, not_false_eq_true, decide_true, cond]; omega
    · by_cases h : m ≤ 3 * U
      · exact Or.inl ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega,
          by dsimp only; omega⟩
      · exact Or.inr (by dsimp only; omega)
  · -- the upper part, from the junction to hi
    refine ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only [Box.mem]; omega, ?_,
      ⟨fun h => ?_, fun h => ?_⟩, ⟨(decide (jx ≠ 0), false), by dsimp only [Box.mem]; omega, ?_⟩, ?_⟩
    · simp only [ne_eq, Prod.mk.injEq]
      intro he
      by_cases hU2 : U % 2 = 1 ∧ (V - m) % 2 = 1
      · rcases hjx1 with rfl | rfl
        · have := hjx2 (by omega) (by omega); omega
        · have := hjx3 rfl; omega
      · have hb : ¬ (U % 2 = 1 ∧ V % 2 = 1) := by omega
        have := c2 hb; omega
    · simp only at h
      have hb := c1 ⟨h.1, by omega⟩
      simp only [col]; omega
    · simp only at h
      have hb : ¬ (U % 2 = 1 ∧ V % 2 = 1) := by omega
      have := c2 hb
      simp only [col]; omega
    · rcases hjx1 with rfl | rfl
      · simp only [ne_eq, not_true_eq_false, decide_false, cond]; omega
      · have : U - 2 ≠ 0 := by omega
        simp only [ne_eq, this, not_false_eq_true, decide_true, cond]; omega
    · by_cases h : V - m ≤ 3 * U
      · exact Or.inl ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega,
          by dsimp only; omega⟩
      · exact Or.inr (by dsimp only; omega)

/-! ## The ring with a corner job below the two-path box -/

/-- Admissibility under the frame of `ringP` (mirror the columns of `M`,
then swap): colours shift uniformly. -/
theorem adm_frameP {s t pa pb : Cell} {W a : ℕ} (hs : s.1 < W ∧ a ≤ s.2) (ht : t.1 < W ∧ a ≤ t.2)
    (hpa : pa.1 < W ∧ a ≤ pa.2) (hpb : pb.1 < W ∧ a ≤ pb.2)
    (h : Adm (s.2 - a, W - 1 - s.1) (t.2 - a, W - 1 - t.1) (pa.2 - a, W - 1 - pa.1)
      (pb.2 - a, W - 1 - pb.1)) : Adm s t pa pb := by
  obtain ⟨hA, hB⟩ := h
  obtain ⟨s1, s2⟩ := s
  obtain ⟨t1, t2⟩ := t
  obtain ⟨a1, a2⟩ := pa
  obtain ⟨b1, b2⟩ := pb
  unfold Adm
  simp only [col] at hA hB hs ht hpa hpb ⊢
  refine ⟨fun e => ?_, fun e => ?_⟩
  · have := hA (by omega); omega
  · have := hB (by omega); omega

theorem ringP_some {n W ws a H V : ℕ} {s t : Cell}
    (hlc : ∀ B x y, B.w + B.h ≤ W + ws + V → InvLC B x y → (lcGo n B x y).isSome)
    (hW : 4 ≤ W) (hws : 4 ≤ ws) (ha : 4 ≤ a) (hH : 4 ≤ H) (hV : a + H + 4 ≤ V)
    (hsh : ShapeOK ⟨0, a, W, H⟩) (hev : evenB ⟨0, a, W, H⟩)
    (hs : (⟨0, a, W, H⟩ : Box).mem s) (ht : (⟨0, a, W, H⟩ : Box).mem t)
    (hw : InvW true H W (s.2 - a, W - 1 - s.1) (t.2 - a, W - 1 - t.1))
    (hcol : ∀ pa pb : Cell, pa ∈ [(W - 1, a + H - 1), (W - 2, a + H - 1)] → pb ∈ [(0, a), (1, a)] →
      Adm s t pa pb → ∃ dy ∈ [0, 1], ∃ sy ∈ [V - 1, V - 2],
        InvLC ⟨0, 0, W, a⟩ (pb.1, a - 1) (W - 1, dy) ∧ InvLC ⟨W, 0, ws, V⟩ (W, dy) (W, sy) ∧
        InvLC ⟨0, a + H, W, V - a - H⟩ (W - 1, sy) (pa.1, a + H)) :
    (ringP n W ws a H V s t).isSome := by
  unfold ringP
  dsimp only
  have hg : 4 ≤ W ∧ 4 ≤ ws ∧ 4 ≤ a ∧ 4 ≤ H ∧ a + H + 4 ≤ V ∧ ShapeOK ⟨0, a, W, H⟩ ∧
      evenB ⟨0, a, W, H⟩ := ⟨hW, hws, ha, hH, hV, hsh, hev⟩
  simp only [hg, not_true_eq_false, ↓reduceIte, and_self]
  obtain ⟨pa', pb', hpa', hpb', hz⟩ := wGo_complete (H + W + 1) true H W _ _ (by omega) hw
  obtain ⟨z, hz'⟩ := Option.isSome_iff_exists.1 hz
  have hev' : H * W % 2 = 0 := by unfold evenB at hev; simp only at hev; rw [Nat.mul_comm]; exact hev
  have hadm' := wCover_adm hH hW hev' (wGo_sound _ _ _ _ _ _ _ _ _ hz')
  simp only [Box.mem] at hs ht
  have hpa2 : pa' = (H - 1, 0) ∨ pa' = (H - 1, 1) := hpa'
  have hpb2 : pb' = (0, W - 1) ∨ pb' = (0, W - 2) := by
    unfold IsPB wB1 at hpb'; simpa using hpb'
  set pa : Cell := (W - 1 - pa'.2, a + pa'.1) with hpa
  set pb : Cell := (W - 1 - pb'.2, a + pb'.1) with hpb
  have mpa : pa ∈ [(W - 1, a + H - 1), (W - 2, a + H - 1)] := by
    rcases hpa2 with rfl | rfl <;> simp only [hpa, List.mem_cons, List.mem_nil_iff, Prod.mk.injEq] <;> omega
  have mpb : pb ∈ [(0, a), (1, a)] := by
    rcases hpb2 with rfl | rfl <;> simp only [hpb, List.mem_cons, List.mem_nil_iff, Prod.mk.injEq] <;> omega
  have epa : (pa.2 - a, W - 1 - pa.1) = pa' := by
    rcases hpa2 with rfl | rfl <;> simp only [hpa, Prod.mk.injEq] <;> omega
  have epb : (pb.2 - a, W - 1 - pb.1) = pb' := by
    rcases hpb2 with rfl | rfl <;> simp only [hpb, Prod.mk.injEq] <;> omega
  have hadm : Adm s t pa pb := by
    refine adm_frameP (W := W) (a := a) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ?_ ?_ ?_
    · rcases hpa2 with rfl | rfl <;> simp only [hpa] <;> omega
    · rcases hpb2 with rfl | rfl <;> simp only [hpb] <;> omega
    · rw [epa, epb]; exact hadm'
  obtain ⟨dy, hdy, sy, hsy, h1, h2, h3⟩ := hcol pa pb mpa mpb hadm
  rw [List.findSome?_isSome_iff]
  refine ⟨pa, mpa, ?_⟩
  rw [List.findSome?_isSome_iff]
  refine ⟨pb, mpb, ?_⟩
  have hwat : (wAt (W + H + 1) ⟨0, a, W, H⟩ (true, false) true true s t pa pb).isSome := by
    unfold wAt
    have hm : (⟨0, a, W, H⟩ : Box).mem s ∧ (⟨0, a, W, H⟩ : Box).mem t ∧
        (⟨0, a, W, H⟩ : Box).mem pa ∧ (⟨0, a, W, H⟩ : Box).mem pb := by
      simp only [Box.mem, hpa, hpb]
      rcases hpa2 with rfl | rfl <;> rcases hpb2 with rfl | rfl <;> simp <;> omega
    simp only [hm, not_true_eq_false, and_self, ↓reduceIte]
    have e : wGo (W + H + 1) true (fU ⟨0, a, W, H⟩ true) (fV ⟨0, a, W, H⟩ true)
        (ffr ⟨0, a, W, H⟩ (true, false) true s) (ffr ⟨0, a, W, H⟩ (true, false) true t)
        (ffr ⟨0, a, W, H⟩ (true, false) true pa) (ffr ⟨0, a, W, H⟩ (true, false) true pb) =
        wGo (H + W + 1) true H W (s.2 - a, W - 1 - s.1) (t.2 - a, W - 1 - t.1) pa' pb' := by
      rw [← epa, ← epb]
      simp only [fU, fV, ffr, cond, ↓reduceIte, Nat.add_comm W H]
      congr 1 <;> ext <;> simp only <;> omega
    rw [e, hz']
    rfl
  refine bind_isSome hwat (fun z _ => ?_)
  rw [List.findSome?_isSome_iff]
  refine ⟨dy, hdy, ?_⟩
  rw [List.findSome?_isSome_iff]
  refine ⟨sy, hsy, ?_⟩
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hdy hsy
  exact bind_isSome (hlc _ _ _ (by dsimp only; omega) h1) (fun _ _ => bind_isSome
    (hlc _ _ _ (by dsimp only; omega) h2) (fun _ _ => map_isSome (hlc _ _ _ (by dsimp only; omega) h3)))

/-- The port-colour condition of `ringP_some` from parities: even strip and
part below, the part above even when the ends' colours differ, odd with the
ends' colour at its corners when they agree. -/
theorem ringP_cols {W ws a H V : ℕ} {s t : Cell} (hW : 4 ≤ W) (hws : 4 ≤ ws) (ha : 4 ≤ a)
    (hH : 4 ≤ H) (hV : a + H + 4 ≤ V) (hwse : ws % 2 = 0) (hDe : (W * a) % 2 = 0)
    (hpar : (col s ≠ col t ∧ (W * (V - a - H)) % 2 = 0) ∨
      (col s = col t ∧ (W * (V - a - H)) % 2 = 1 ∧ (a + H) % 2 = col s))
    (hA3 : W ≤ 3 * (V - a - H) ∨ 8 ≤ V - a - H) :
    ∀ pa pb : Cell, pa ∈ [(W - 1, a + H - 1), (W - 2, a + H - 1)] → pb ∈ [(0, a), (1, a)] →
      Adm s t pa pb → ∃ dy ∈ [0, 1], ∃ sy ∈ [V - 1, V - 2],
        InvLC ⟨0, 0, W, a⟩ (pb.1, a - 1) (W - 1, dy) ∧ InvLC ⟨W, 0, ws, V⟩ (W, dy) (W, sy) ∧
        InvLC ⟨0, a + H, W, V - a - H⟩ (W - 1, sy) (pa.1, a + H) := by
  intro pa pb hpa hpb hadm
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpa hpb
  obtain ⟨hA1, hA2⟩ := hadm
  have hdy : ∃ dy ∈ [0, 1], col (W - 1, dy) = col pb := by
    by_cases h : col (W - 1, 0) = col pb
    · exact ⟨0, by simp, h⟩
    · refine ⟨1, by simp, ?_⟩
      have := col_lt pb
      simp only [col] at h ⊢; omega
  obtain ⟨dy, hdym, hdyc⟩ := hdy
  have hsy : ∃ sy ∈ [V - 1, V - 2], col (W, sy) = col pb := by
    by_cases h : col (W, V - 1) = col pb
    · exact ⟨V - 1, by simp, h⟩
    · refine ⟨V - 2, by simp, ?_⟩
      have := col_lt pb
      simp only [col] at h ⊢; omega
  obtain ⟨sy, hsym, hsyc⟩ := hsy
  refine ⟨dy, hdym, sy, hsym, ?_, ?_, ?_⟩
  all_goals simp only [List.mem_cons, List.mem_nil_iff, or_false] at hdym hsym
  · -- the part below
    refine ⟨hW, by dsimp only; omega, ⟨fun h => ?_, fun _ => ?_⟩, (false, true), (true, false),
      by simp, ?_, ?_, ?_⟩
    · exfalso; simp only at h; rw [Nat.mul_mod, h.1, h.2] at hDe; simp at hDe
    · rcases hpb with rfl | rfl <;> simp only [col] at hdyc ⊢ <;> omega
    · rcases hpb with rfl | rfl <;> exact ⟨by dsimp only [Box.mem]; omega, by dsimp only [cond]; omega⟩
    · exact ⟨by dsimp only [Box.mem]; omega, by dsimp only [cond]; omega⟩
    · by_cases h3 : a < W
      · exact Or.inr (Or.inr (Or.inr ⟨by dsimp only; omega, by simp⟩))
      · by_cases h4 : W < a
        · exact Or.inr (Or.inr (Or.inl ⟨by dsimp only; omega, by simp⟩))
        · exact Or.inl ⟨hW, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩
  · -- the strip
    refine ⟨hws, by dsimp only; omega, ⟨fun h => ?_, fun _ => ?_⟩, (false, false), (false, true),
      by simp, ?_, ?_, ?_⟩
    · exfalso; simp only at h; omega
    · simp only [col] at hdyc hsyc ⊢; omega
    · exact ⟨by dsimp only [Box.mem]; omega, by dsimp only [cond]; omega⟩
    · exact ⟨by dsimp only [Box.mem]; omega, by dsimp only [cond]; omega⟩
    · by_cases h3 : ws < V
      · exact Or.inr (Or.inr (Or.inl ⟨by dsimp only; omega, by simp⟩))
      · exact Or.inr (Or.inl (by dsimp only; omega))
  · -- the part above
    refine ⟨hW, by dsimp only; omega, ⟨fun h => ?_, fun h => ?_⟩, (true, true), (true, false),
      by simp, ?_, ?_, ?_⟩
    · simp only at h
      rcases hpar with ⟨hd, he⟩ | ⟨hd, ho, hc⟩
      · exfalso; rw [Nat.mul_mod, h.1, h.2] at he; simp at he
      · have h1 := hA1 hd
        rcases hpa with rfl | rfl <;> rcases hpb with rfl | rfl <;>
          simp only [col] at * <;> omega
    · simp only at h
      rcases hpar with ⟨hd, he⟩ | ⟨hd, ho, hc⟩
      · have h2 := hA2 hd
        rcases hpa with rfl | rfl <;> rcases hpb with rfl | rfl <;>
          simp only [col] at * <;> omega
      · exfalso; apply h
        constructor <;> by_contra hc' <;> simp only [Nat.mod_two_ne_one] at hc' <;>
          rw [Nat.mul_mod] at ho <;> simp [hc'] at ho
    · exact ⟨by dsimp only [Box.mem]; omega, by dsimp only [cond]; omega⟩
    · rcases hpa with rfl | rfl <;> exact ⟨by dsimp only [Box.mem]; omega, by dsimp only [cond]; omega⟩
    · by_cases h3 : W < V - a - H
      · exact Or.inr (Or.inr (Or.inl ⟨by dsimp only; omega, by simp⟩))
      · by_cases h4 : W ≤ 3 * (V - a - H)
        · exact Or.inl ⟨hW, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩
        · exact Or.inr (Or.inl (by dsimp only; omega))

/-! ## Rings with both ends in the two-path box -/

/-- The W invariant of a two-path box `W × H` at the origin (layout O) whose
ends stay at least 3 columns from its right side, off its top row and away
from the corner `(0, 0)`. -/
theorem invW_O {W H : ℕ} {s t : Cell} (hW : 9 ≤ W) (hH : 9 ≤ H) (hWH : W ≤ 3 * H) (hHW : H ≤ 3 * W)
    (hev : (W * H) % 2 = 0) (hs1 : s.1 + 3 ≤ W) (hs2 : s.2 + 2 ≤ H) (ht1 : t.1 + 3 ≤ W)
    (ht2 : t.2 + 2 ≤ H) (hs0 : 2 ≤ s.1 + s.2) (ht0 : 2 ≤ t.1 + t.2) (hst : s ≠ t) :
    InvW false W H s t := by
  obtain ⟨s1, s2⟩ := s
  obtain ⟨t1, t2⟩ := t
  simp only [ne_eq, Prod.mk.injEq] at hst hs1 hs2 ht1 ht2 hs0 ht0
  refine ⟨⟨by dsimp only [boxO]; omega, by dsimp only [boxO]; omega, by dsimp only [boxO]; omega,
    by dsimp only [boxO]; omega⟩, hev, ⟨by dsimp only [boxO]; omega, by dsimp only [boxO]; omega,
    by dsimp only [boxO]; omega, by dsimp only [boxO]; omega⟩,
    ⟨by dsimp only [boxO]; omega, by dsimp only [boxO]; omega, by dsimp only [boxO]; omega,
    by dsimp only [boxO]; omega⟩, by simp only [ne_eq, Prod.mk.injEq]; exact hst,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | (simp only [ne_eq, Prod.mk.injEq, wB1, Bool.false_eq_true, ↓reduceIte]; omega)
    | skip
  · unfold wTrap trapAt Adj; omega
  · unfold wInf; intro h; exact absurd h.2.1 (by omega)

/-- The W invariant of a two-path box in the frame of `ringP`: the ends,
mapped to `(y - a, W - 1 - x)`, stay off the box's bottom and top rows. -/
theorem invW_P {W H a : ℕ} {s t : Cell} (hW : 9 ≤ W) (hH : 9 ≤ H) (hWH : W ≤ 3 * H) (hHW : H ≤ 3 * W)
    (hev : (H * W) % 2 = 0) (hs1 : s.1 < W) (ht1 : t.1 < W) (hs2 : a + 1 ≤ s.2) (hs3 : s.2 + 2 ≤ a + H)
    (ht2 : a + 1 ≤ t.2) (ht3 : t.2 + 2 ≤ a + H) (hst : s ≠ t) :
    InvW true H W (s.2 - a, W - 1 - s.1) (t.2 - a, W - 1 - t.1) := by
  obtain ⟨s1, s2⟩ := s
  obtain ⟨t1, t2⟩ := t
  simp only [ne_eq, Prod.mk.injEq] at hst hs1 hs2 hs3 ht1 ht2 ht3
  refine ⟨⟨by dsimp only [boxO]; omega, by dsimp only [boxO]; omega, by dsimp only [boxO]; omega,
    by dsimp only [boxO]; omega⟩, hev, ⟨by dsimp only [boxO]; omega, by dsimp only [boxO]; omega,
    by dsimp only [boxO]; omega, by dsimp only [boxO]; omega⟩,
    ⟨by dsimp only [boxO]; omega, by dsimp only [boxO]; omega, by dsimp only [boxO]; omega,
    by dsimp only [boxO]; omega⟩, by simp only [ne_eq, Prod.mk.injEq]; omega,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | (simp only [ne_eq, Prod.mk.injEq, wB1, ↓reduceIte]; omega)
    | skip
  · unfold wTrap trapAt Adj; omega
  · unfold wInf; simp

/-- Strip width of a two-interior ring: half the width when the ends stay 3
columns left of it, else about a quarter. -/
def wsT (U g : ℕ) : ℕ := if g + 3 + evenOf (U / 2) ≤ U then evenOf (U / 2) else evenOf (max 4 (U / 4))

theorem wsT_facts (U g : ℕ) : wsT U g ∈ wsL U ∧ wsT U g % 2 = 0 ∧
    (wsT U g = evenOf (U / 2) ∨ wsT U g = evenOf (max 4 (U / 4))) := by
  have e1 := evenOf_facts (U / 2)
  have e2 := evenOf_facts (max 4 (U / 4))
  unfold wsT; split_ifs
  · refine ⟨by unfold evenOf wsL; split_ifs <;> simp, e1.1, Or.inl rfl⟩
  · refine ⟨by unfold evenOf wsL; split_ifs <;> simp, e2.1, Or.inr rfl⟩

/-- Parities of the part above a two-path box over the full height of the
ring (both ends in the box): `ws` even, the box height even when `U` is odd. -/
theorem ringT_par {U V ws a H : ℕ} {s t : Cell} (hwse : ws % 2 = 0) (hwsU : ws ≤ U)
    (hHV : a + H ≤ V) (hH : U % 2 = 1 → H % 2 = 0) (ha : U % 2 = 1 → a % 2 = 0)
    (hc : Compat (boxO U V) s t) :
    (col s ≠ col t ∧ ((U - ws) * (V - a - H)) % 2 = 0) ∨
      (col s = col t ∧ ((U - ws) * (V - a - H)) % 2 = 1 ∧ (a + H) % 2 = col s) := by
  obtain ⟨c1, c2⟩ := hc
  rcases Nat.even_or_odd U with ⟨r, hr⟩ | ⟨r, hr⟩
  · left
    refine ⟨c2 (by simp only [boxO]; omega), ?_⟩
    have : (U - ws) % 2 = 0 := by omega
    rw [Nat.mul_mod, this]; simp
  · have hH' := hH (by omega)
    have ha' := ha (by omega)
    by_cases hV : V % 2 = 0
    · left
      refine ⟨c2 (by simp only [boxO]; omega), ?_⟩
      have h1 : (V - a - H) % 2 = 0 := by omega
      rw [Nat.mul_mod, h1]; simp
    · right
      have hd := c1 ⟨by simp only [boxO]; omega, by simp only [boxO]; omega⟩
      simp only [boxO] at hd
      refine ⟨by omega, ?_, by omega⟩
      have h1 : (U - ws) % 2 = 1 := by omega
      have h2 : (V - a - H) % 2 = 1 := by omega
      rw [Nat.mul_mod, h1, h2]

set_option maxHeartbeats 1000000 in
/-- The ring with both ends in a two-path box on the bottom side. -/
theorem ringCanO_some {n U V dh : ℕ} {s t : Cell} (hn : U + V < n) (hU : 20 ≤ U)
    (hs : (boxO U V).mem s) (ht : (boxO U V).mem t) (hst : s ≠ t) (hc : Compat (boxO U V) s t)
    (hs0 : 2 ≤ s.1 + s.2) (ht0 : 2 ≤ t.1 + t.2)
    (hg : max s.1 t.1 + 3 + wsT U (max s.1 t.1) ≤ U) (hdh : dh ≤ 1)
    (hpar : U % 2 = 1 → (max (max s.2 t.2 + 1) (U - wsT U (max s.1 t.1)) + dh) % 2 = 0)
    (hmar : max s.2 t.2 + 2 ≤ max (max s.2 t.2 + 1) (U - wsT U (max s.1 t.1)) + dh)
    (h3 : max (max s.2 t.2 + 1) (U - wsT U (max s.1 t.1)) + dh ≤ 3 * (U - wsT U (max s.1 t.1)))
    (hV : max (max s.2 t.2 + 1) (U - wsT U (max s.1 t.1)) + dh + abL U ≤ V) :
    (ringCan n U V s t).isSome := by
  obtain ⟨wm, wse, wsc⟩ := wsT_facts U (max s.1 t.1)
  have e1 := evenOf_facts (U / 2)
  have e2 := evenOf_facts (max 4 (U / 4))
  unfold ringCan
  dsimp only
  rw [List.findSome?_isSome_iff]
  refine ⟨wsT U (max s.1 t.1), wm, ?_⟩
  generalize wsT U (max s.1 t.1) = ws at hg hpar hmar h3 hV wse wsc
  have hW : 9 ≤ U - ws := by omega
  have hWs : ¬ (U - ws ≤ s.1 ∨ U - ws ≤ t.1) := by omega
  simp only [hWs, ↓reduceIte]
  refine orElse_isSome (Or.inl ?_)
  rw [List.findSome?_isSome_iff]
  refine ⟨dh, by simp; omega, ?_⟩
  generalize hH : max (max s.2 t.2 + 1) (U - ws) + dh = H at hpar hmar h3 hV
  have hH1 : U - ws ≤ H := by omega
  have hc1 : H ≤ 3 * (U - ws) ∧ H + abL U ≤ V := ⟨h3, hV⟩
  simp only [hc1, and_self, ↓reduceIte]
  replace hV : H + 4 ≤ V := by have := abL_facts U; omega
  have hevM : (U - ws) * H % 2 = 0 := by
    rcases Nat.even_or_odd U with ⟨r, hr⟩ | ⟨r, hr⟩
    · have : (U - ws) % 2 = 0 := by omega
      rw [Nat.mul_mod, this]; simp
    · have : H % 2 = 0 := hpar (by omega)
      rw [Nat.mul_mod, this]; simp
  have hpT := ringT_par (a := 0) (H := H) wse (by omega) (by omega) hpar (fun _ => rfl) hc
  simp only [Nat.zero_add, Nat.sub_zero] at hpT
  simp only [boxO, Box.mem] at hs ht
  have hinv : InvW false (U - ws) H (s.1, s.2 - 0) (t.1, t.2 - 0) := by
    have h0 := invW_O (W := U - ws) (H := H) (by omega) (by omega) (by omega) (by omega) hevM
      (by omega) (by omega) (by omega) (by omega) hs0 ht0 hst
    simpa only [Nat.sub_zero] using h0
  have hcols := ringO_cols (W := U - ws) (ws := ws) (y0 := 0) (H := H) (V := V) (s := s) (t := t)
    (by omega) (by omega) (by omega) (by omega) wse (by simpa using hpT)
  have hring := ringO_some (n := n) (W := U - ws) (ws := ws) (y0 := 0) (H := H) (V := V) (s := s) (t := t)
    (fun B x y hb hi => lcGo_complete _ _ _ _ (by omega) hi) (by omega) (by omega) (by omega)
    (by omega) ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩
    hevM (by dsimp only [Box.mem]; omega) (by dsimp only [Box.mem]; omega) hinv hcols
  simpa using hring

set_option maxHeartbeats 1000000 in
/-- The ring with both ends in a two-path box above a corner job. -/
theorem ringCanP_some {n U V dh da H a : ℕ} {s t : Cell} (hn : U + V < n) (hU : 20 ≤ U)
    (hs : (boxO U V).mem s) (ht : (boxO U V).mem t) (hst : s ≠ t) (hc : Compat (boxO U V) s t)
    (hg : max s.1 t.1 + 3 + wsT U (max s.1 t.1) ≤ U) (hdh : dh ≤ 1) (hda : da ≤ 1)
    (hHd : H = max (max s.2 t.2 - min s.2 t.2 + 2) (U - wsT U (max s.1 t.1)) + dh)
    (had : a = (if min s.2 t.2 ≤ clampN (min s.2 t.2 - (H - (max s.2 t.2 - min s.2 t.2 + 1)) / 2) 8
        (V - 4 - H) ∧ 9 ≤ min s.2 t.2 then min s.2 t.2 - 1
      else clampN (min s.2 t.2 - (H - (max s.2 t.2 - min s.2 t.2 + 1)) / 2) 8 (V - 4 - H)) - da)
    (hpH : U % 2 = 1 → H % 2 = 0) (hpa : U % 2 = 1 → a % 2 = 0)
    (hc1 : H ≤ 3 * (U - wsT U (max s.1 t.1)) ∧ max 8 (U / 6) ≤ a ∧ a ≤ min s.2 t.2 ∧ max s.2 t.2 < a + H ∧
      a + H + abL U ≤ V)
    (hmar : a + 1 ≤ min s.2 t.2 ∧ max s.2 t.2 + 2 ≤ a + H)
    (hA3 : U - wsT U (max s.1 t.1) ≤ 3 * (V - a - H) ∨ 8 ≤ V - a - H) :
    (ringCan n U V s t).isSome := by
  obtain ⟨wm, wse, wsc⟩ := wsT_facts U (max s.1 t.1)
  have e1 := evenOf_facts (U / 2)
  have e2 := evenOf_facts (max 4 (U / 4))
  unfold ringCan
  dsimp only
  rw [List.findSome?_isSome_iff]
  refine ⟨wsT U (max s.1 t.1), wm, ?_⟩
  generalize wsT U (max s.1 t.1) = ws at hg hHd hc1 hA3 wse wsc had
  have hW : 9 ≤ U - ws := by omega
  have hWs : ¬ (U - ws ≤ s.1 ∨ U - ws ≤ t.1) := by omega
  simp only [hWs, ↓reduceIte]
  refine orElse_isSome (Or.inr ?_)
  rw [List.findSome?_isSome_iff]
  refine ⟨dh, by simp; omega, ?_⟩
  rw [List.findSome?_isSome_iff]
  refine ⟨da, by simp; omega, ?_⟩
  rw [← hHd, ← had]
  simp only [hc1, and_self, ↓reduceIte]
  obtain ⟨c3, c8, cal, chi, cV⟩ := hc1
  replace c8 : 8 ≤ a := by omega
  replace cV : a + H + 4 ≤ V := by have := abL_facts U; omega
  have hevM : (U - ws) * H % 2 = 0 := by
    rcases Nat.even_or_odd U with ⟨r, hr⟩ | ⟨r, hr⟩
    · have : (U - ws) % 2 = 0 := by omega
      rw [Nat.mul_mod, this]; simp
    · have : H % 2 = 0 := hpH (by omega)
      rw [Nat.mul_mod, this]; simp
  have hevM' : H * (U - ws) % 2 = 0 := by rw [Nat.mul_comm]; exact hevM
  have hDe : (U - ws) * a % 2 = 0 := by
    rcases Nat.even_or_odd U with ⟨r, hr⟩ | ⟨r, hr⟩
    · have : (U - ws) % 2 = 0 := by omega
      rw [Nat.mul_mod, this]; simp
    · have : a % 2 = 0 := hpa (by omega)
      rw [Nat.mul_mod, this]; simp
  have hpT := ringT_par (a := a) (H := H) wse (by omega) (by omega) hpH hpa hc
  simp only [boxO, Box.mem] at hs ht
  have hHW : U - ws ≤ H := by omega
  have hinv := invW_P (W := U - ws) (H := H) (a := a) (s := s) (t := t) (by omega) (by omega)
    (by omega) c3 hevM' (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hst
  have hcols := ringP_cols (W := U - ws) (ws := ws) (a := a) (H := H) (V := V) (s := s) (t := t)
    (by omega) (by omega) (by omega) (by omega) cV wse hDe hpT hA3
  exact ringP_some (fun B x y hb hi => lcGo_complete _ _ _ _ (by omega) hi) (by omega) (by omega)
    (by omega) (by omega) cV ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega,
      by dsimp only; omega⟩ hevM (by dsimp only [Box.mem]; omega) (by dsimp only [Box.mem]; omega)
    hinv hcols

/-! ## Bands -/

set_option maxHeartbeats 1000000 in
/-- Pieces of the band touching the bottom, given its height `H` (even) and
column `c1`: left part from the cell next to its top-left corner to `s`,
the part above from `(u, H)` to `(U - 1 - v, H)`, the right part from
`(U - 1 - v, H - 1)` to `t`. -/
theorem bandLowPieces_some {n U V H c1 : ℕ} {s t : Cell} (hn : U + V < n) (hU : 20 ≤ U)
    (hs : (boxO U V).mem s) (ht : (boxO U V).mem t) (hc : Compat (boxO U V) s t)
    (hH4 : 4 ≤ H) (hHe : H % 2 = 0) (hHV : H + 8 ≤ V) (hsH : s.2 < H) (htH : t.2 < H)
    (hsc : s.1 < c1) (htc : c1 ≤ t.1) (hL : ShapeOK ⟨0, 0, c1, H⟩) (hR : ShapeOK ⟨c1, 0, U - c1, H⟩) :
    ([0, 1].findSome? fun u => [0, 1].findSome? fun v =>
      (onePath ⟨0, 0, c1, H⟩ (u, H - 1) s).bind fun P1 =>
        (lcGo n ⟨0, H, U, V - H⟩ (u, H) (U - 1 - v, H)).bind fun P2 =>
          (onePath ⟨c1, 0, U - c1, H⟩ (U - 1 - v, H - 1) t).map fun P3 => P1.reverse ++ P2 ++ P3).isSome := by
  obtain ⟨c1', c2'⟩ := hc
  obtain ⟨s1, s2⟩ := s
  obtain ⟨t1, t2⟩ := t
  simp only [boxO, Box.mem] at hs ht c1' c2'
  simp only [col] at c1' c2'
  simp only at hsH htH hsc htc ⊢
  obtain ⟨l1, l2, l3, l4⟩ := hL
  obtain ⟨r1, r2, r3, r4⟩ := hR
  dsimp only at l1 l2 l3 l4 r1 r2 r3 r4
  -- the cell next to the left part's top-left corner: the colour other than s's
  have hu : ∃ u ∈ [0, 1], (u + (H - 1)) % 2 = 1 - (s1 + s2) % 2 ∧ u ≤ 1 := by
    by_cases h : (0 + (H - 1)) % 2 = 1 - (s1 + s2) % 2
    · exact ⟨0, by simp, h, by omega⟩
    · exact ⟨1, by simp, by omega, by omega⟩
  obtain ⟨u, hum, huc, hu1⟩ := hu
  -- the part above: even (colour other than (u, H)'s) or odd (the corner colour, here s's)
  have hv : ∃ v ∈ [0, 1], ((U - 1 - v + H) % 2 ≠ (u + H) % 2 ∨ (U % 2 = 1 ∧ V % 2 = 1 ∧
      (U - 1 - v + H) % 2 = 0)) ∧ ((U % 2 = 1 ∧ V % 2 = 1) → (U - 1 - v + H) % 2 = 0) ∧ v ≤ 1 := by
    by_cases hodd : U % 2 = 1 ∧ V % 2 = 1
    · by_cases h : (U - 1 - 0 + H) % 2 = 0
      · exact ⟨0, by simp, Or.inr ⟨hodd.1, hodd.2, h⟩, fun _ => h, by omega⟩
      · exact ⟨1, by simp, Or.inr ⟨hodd.1, hodd.2, by omega⟩, fun _ => by omega, by omega⟩
    · by_cases h : (U - 1 - 0 + H) % 2 ≠ (u + H) % 2
      · exact ⟨0, by simp, Or.inl h, fun h' => absurd h' hodd, by omega⟩
      · exact ⟨1, by simp, Or.inl (by omega), fun h' => absurd h' hodd, by omega⟩
  obtain ⟨v, hvm, hvc, hvo, hv1⟩ := hv
  rw [List.findSome?_isSome_iff]
  refine ⟨u, hum, ?_⟩
  rw [List.findSome?_isSome_iff]
  refine ⟨v, hvm, ?_⟩
  refine bind_isSome (onePath_complete ?_) (fun P1 _ => bind_isSome
    (lcGo_complete _ _ _ _ (by dsimp only; omega) ?_) (fun P2 _ => map_isSome (onePath_complete ?_)))
  · -- the left part
    refine ⟨⟨l1, l2, l3, l4⟩, by dsimp only [Box.mem]; omega, by simp only [ne_eq, Prod.mk.injEq]; omega,
      ⟨fun h => ?_, fun _ => by simp only [col]; omega⟩, (false, true),
      by dsimp only [Box.mem]; omega, by dsimp only [cond]; omega⟩
    exfalso; simp only at h; omega
  · -- the part above
    refine ⟨by dsimp only; omega, by dsimp only; omega, ⟨fun h => ?_, fun h => ?_⟩, (false, false),
      (true, false), by simp, ⟨by dsimp only [Box.mem]; omega, by dsimp only [cond]; omega⟩,
      ⟨by dsimp only [Box.mem]; omega, by dsimp only [cond]; omega⟩, Or.inr (Or.inl (by dsimp only; omega))⟩
    · simp only at h
      have hodd : U % 2 = 1 ∧ V % 2 = 1 := ⟨h.1, by omega⟩
      have h1 := hvo hodd
      have h2 := c1' hodd
      simp only [col]; omega
    · simp only at h
      simp only [col]
      rcases hvc with hvc | ⟨hu1', hv1', _⟩
      · exact hvc.symm
      · exfalso; apply h; exact ⟨hu1', by omega⟩
  · -- the right part
    refine ⟨⟨r1, r2, r3, r4⟩, by dsimp only [Box.mem]; omega, by simp only [ne_eq, Prod.mk.injEq]; omega,
      ⟨fun h => ?_, fun h => ?_⟩, (true, true), by dsimp only [Box.mem]; omega, by dsimp only [cond]; omega⟩
    · exfalso; simp only at h; omega
    · simp only [col]
      by_cases hodd : U % 2 = 1 ∧ V % 2 = 1
      · have h1 := hvo hodd
        have h2 := c1' hodd
        omega
      · have h2 := c2' hodd
        rcases hvc with hvc | ⟨hu1', hv1', _⟩
        · omega
        · exact absurd ⟨hu1', hv1'⟩ hodd

theorem ite_none_isSome {α : Type} {c : Prop} [Decidable c] {x : Option α} (hc : ¬ c)
    (hx : x.isSome) : (if c then none else x).isSome := by
  simp [hc, hx]

set_option maxHeartbeats 1000000 in
/-- The band touching the bottom (`s` left of `t`): height
`H0 + H0 % 2`, first column choice. -/
theorem bandLow_some {n U V : ℕ} {s t : Cell} (hn : U + V < n) (hU : 20 ≤ U)
    (hs : (boxO U V).mem s) (ht : (boxO U V).mem t) (hc : Compat (boxO U V) s t) (hst : s.1 < t.1)
    (hl : min s.2 t.2 ≤ max 8 ((U + 2) / 3))
    (hcw : max 4 ((max 4 (max (max s.2 t.2 + 1) (U / 3)) + max 4 (max (max s.2 t.2 + 1) (U / 3)) % 2 + 2) / 3)
      ≤ t.1)
    (hcw2 : s.1 + 1 + max 4 ((max 4 (max (max s.2 t.2 + 1) (U / 3)) +
      max 4 (max (max s.2 t.2 + 1) (U / 3)) % 2 + 2) / 3) ≤ U)
    (hHV : max 4 (max (max s.2 t.2 + 1) (U / 3)) + max 4 (max (max s.2 t.2 + 1) (U / 3)) % 2 + abL U ≤ V)
    (hHU : max 4 (max (max s.2 t.2 + 1) (U / 3)) + max 4 (max (max s.2 t.2 + 1) (U / 3)) % 2 ≤ U) :
    (bandCan n U V s t).isSome := by
  have hab := abL_facts U
  unfold bandCan
  simp only [hl, ↓reduceIte]
  generalize hH0 : max 4 (max (max s.2 t.2 + 1) (U / 3)) = H0 at hcw hcw2 hHV hHU ⊢
  rw [List.findSome?_isSome_iff]
  refine ⟨H0 % 2, by simp; omega, ?_⟩
  rw [List.findSome?_isSome_iff]
  refine ⟨0, by simp, ?_⟩
  generalize hH : H0 + H0 % 2 = H at hcw hcw2 hHV hHU ⊢
  have hHe : H % 2 = 0 := by omega
  have hHh : max s.2 t.2 < H := by omega
  refine ite_none_isSome (by intro hb; simp at hb; omega) ?_
  generalize hcw' : max 4 ((H + 2) / 3) = cw at hcw hcw2 ⊢
  rw [List.findSome?_isSome_iff]
  refine ⟨0, by simp, ?_⟩
  rw [List.findSome?_isSome_iff]
  refine ⟨0, by simp, ?_⟩
  generalize hc1 : max (max (s.1 + 1) cw) (min (U / 3) (t.1 - cw)) = c1
  have hc1a : s.1 < c1 ∧ c1 ≤ t.1 ∧ cw ≤ c1 ∧ c1 + cw ≤ U := by omega
  have hH3 : U / 3 ≤ H := by omega
  have hLs : ShapeOK ⟨0, 0, c1, H⟩ := ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega,
    by dsimp only; omega⟩
  have hRs : ShapeOK ⟨c1, 0, U - c1, H⟩ := ⟨by dsimp only; omega, by dsimp only; omega,
    by dsimp only; omega, by dsimp only; omega⟩
  simp only [Nat.add_zero]
  refine ite_none_isSome ?_ ?_
  · simp only [hLs, hRs, not_true_eq_false, or_false]; omega
  exact bandLowPieces_some hn hU hs ht hc (by omega) hHe (by omega) (by omega) (by omega) hc1a.1 hc1a.2.1
    hLs hRs

/-- Left part of the middle band. -/
theorem bm_left {a c1 H u s1 s2 : ℕ} (hL : ShapeOK ⟨0, a, c1, H⟩) (hHe : H % 2 = 0)
    (hsr : a ≤ s2 ∧ s2 < a + H) (hsc : s1 < c1) (hu : u ≤ 1)
    (huc : (u + (a + H - 1)) % 2 = 1 - (s1 + s2) % 2) : InvS ⟨0, a, c1, H⟩ (u, a + H - 1) (s1, s2) := by
  obtain ⟨l1, l2, l3, l4⟩ := hL
  dsimp only at l1 l2 l3 l4
  refine ⟨⟨l1, l2, l3, l4⟩, by dsimp only [Box.mem]; omega, by simp only [ne_eq, Prod.mk.injEq]; omega,
    ⟨fun h => ?_, fun _ => by simp only [col]; omega⟩, (false, true),
    by dsimp only [Box.mem]; omega, by dsimp only [cond]; omega⟩
  exfalso; simp only at h; omega

/-- The part above the middle band. -/
theorem bm_above {U V a H c2 u v : ℕ} (hU : 20 ≤ U) (hV : a + H + 4 ≤ V) (hu : u ≤ 1) (hv : v ≤ 1)
    (hc2 : 8 ≤ c2) (hc2U : c2 ≤ U)
    (hcol : (U % 2 = 1 ∧ (V - (a + H)) % 2 = 1 → (u + (a + H)) % 2 = (a + H) % 2 ∧
        (c2 - 1 - v + (a + H)) % 2 = (a + H) % 2) ∧
      (¬ (U % 2 = 1 ∧ (V - (a + H)) % 2 = 1) → (u + (a + H)) % 2 ≠ (c2 - 1 - v + (a + H)) % 2))
    (hA : ShapeOK ⟨0, a + H, U, V - (a + H)⟩ ∨ 20 ≤ V - (a + H)) :
    InvLS ⟨0, a + H, U, V - (a + H)⟩ (u, a + H) (c2 - 1 - v, a + H) := by
  refine ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only [Box.mem]; omega,
    by simp only [ne_eq, Prod.mk.injEq]; omega, ⟨fun h => ?_, fun h => ?_⟩,
    ⟨(false, false), by dsimp only [Box.mem]; omega, by dsimp only [cond]; omega⟩, ?_⟩
  · simp only at h; have := hcol.1 h; simp only [col]; omega
  · simp only at h; have := hcol.2 h; simp only [col]; omega
  · rcases hA with h | h
    · exact Or.inl h
    · exact Or.inr (by dsimp only; omega)

/-- The middle column. -/
theorem bm_mid {a H c1 c2 v z : ℕ} (hM : ShapeOK ⟨c1, a, c2 - c1, H⟩) (hHe : H % 2 = 0)
    (hc12 : c1 + 4 ≤ c2) (hv : v ≤ 1) (hz : z ≤ 1) (hzc : (c1 + z + a) % 2 = (c2 - 1 - v + (a + H)) % 2) :
    Inv1 ⟨c1, a, c2 - c1, H⟩ (c2 - 1 - v, a + H - 1) (c1 + z, a) := by
  obtain ⟨m1, m2, m3, m4⟩ := hM
  dsimp only at m1 m2 m3 m4
  refine ⟨⟨m1, m2, m3, m4⟩, ⟨fun h => ?_, fun _ => by simp only [col]; omega⟩, (true, true),
    (false, false), by simp, ⟨by dsimp only [Box.mem]; omega, by dsimp only [cond]; omega⟩,
    ⟨by dsimp only [Box.mem]; omega, by dsimp only [cond]; omega⟩⟩
  exfalso; simp only at h; omega

/-- The part below the middle band. -/
theorem bm_below {U a c1 y z e : ℕ} (hU : 20 ≤ U) (ha8 : max 8 ((U + 2) / 3) ≤ a) (hDe : (U * a) % 2 = 0)
    (hc1 : c1 + 8 ≤ U) (hy : y ≤ 1) (hz : z ≤ 1) (hzc : (c1 + z + a) % 2 = e)
    (hyc : (U - 1 - y + (a - 1)) % 2 = e) :
    InvLS ⟨0, 0, U, a⟩ (U - 1 - y, a - 1) (c1 + z, a - 1) := by
  refine ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only [Box.mem]; omega,
    by simp only [ne_eq, Prod.mk.injEq]; omega,
    ⟨fun h => ?_, fun _ => by simp only [col]; omega⟩,
    ⟨(true, true), by dsimp only [Box.mem]; omega, by dsimp only [cond]; omega⟩, ?_⟩
  · exfalso; simp only at h; rw [Nat.mul_mod, h.1, h.2] at hDe; simp at hDe
  · by_cases h3 : a ≤ 3 * U
    · exact Or.inl ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩
    · exact Or.inr (by dsimp only; omega)

/-- Right part of the middle band. -/
theorem bm_right {U a H c2 y t1 t2 : ℕ} (hR : ShapeOK ⟨c2, a, U - c2, H⟩) (hHe : H % 2 = 0)
    (htr : a ≤ t2 ∧ t2 < a + H) (htc : c2 ≤ t1) (ht1 : t1 < U) (hy : y ≤ 1)
    (hyc : (U - 1 - y + a) % 2 ≠ (t1 + t2) % 2) : InvS ⟨c2, a, U - c2, H⟩ (U - 1 - y, a) (t1, t2) := by
  obtain ⟨r1, r2, r3, r4⟩ := hR
  dsimp only at r1 r2 r3 r4
  refine ⟨⟨r1, r2, r3, r4⟩, by dsimp only [Box.mem]; omega, by simp only [ne_eq, Prod.mk.injEq]; omega,
    ⟨fun h => ?_, fun _ => by simp only [col]; omega⟩, (true, false), by dsimp only [Box.mem]; omega,
    by dsimp only [cond]; omega⟩
  exfalso; simp only at h; omega

/-- Colour choices of the middle band: the junction cells `u`, `v`, `z`, `y`
and the colour `e` of the cell above the middle column. -/
theorem bm_cols {U V a H c1 c2 cs ct : ℕ} (hHe : H % 2 = 0) (hae : U % 2 = 1 → a % 2 = 0) (ha1 : 1 ≤ a)
    (hH1 : 1 ≤ H) (hc2 : 2 ≤ c2) (hU2 : 2 ≤ U) (hcs : cs < 2) (hct : ct < 2) (hVa : a + H ≤ V)
    (hodd : U % 2 = 1 → V % 2 = 1 → cs = 0 ∧ ct = 0)
    (heven : ¬ (U % 2 = 1 ∧ V % 2 = 1) → cs ≠ ct) :
    ∃ u v z y, u ≤ 1 ∧ v ≤ 1 ∧ z ≤ 1 ∧ y ≤ 1 ∧ (u + (a + H - 1)) % 2 = 1 - cs ∧
      ((U % 2 = 1 ∧ (V - (a + H)) % 2 = 1 → (u + (a + H)) % 2 = (a + H) % 2 ∧
          (c2 - 1 - v + (a + H)) % 2 = (a + H) % 2) ∧
        (¬ (U % 2 = 1 ∧ (V - (a + H)) % 2 = 1) → (u + (a + H)) % 2 ≠ (c2 - 1 - v + (a + H)) % 2)) ∧
      (c1 + z + a) % 2 = (c2 - 1 - v + (a + H)) % 2 ∧
      (U - 1 - y + (a - 1)) % 2 = (c1 + z + a) % 2 ∧ (U - 1 - y + a) % 2 ≠ ct := by
  by_cases ho : U % 2 = 1 ∧ V % 2 = 1
  · obtain ⟨h1, h2⟩ := hodd ho.1 ho.2
    have ha := hae ho.1
    refine ⟨(1 - cs + (a + H - 1)) % 2, (c2 - 1 + (a + H) + cs) % 2, (c1 + a + cs) % 2,
      (U - 1 + (a - 1) + cs) % 2, by omega, by omega, by omega, by omega, by omega, ⟨fun _ => ?_, fun h => ?_⟩,
      by omega, by omega, by omega⟩
    · omega
    · exfalso; apply h; exact ⟨ho.1, by omega⟩
  · have hne := heven ho
    refine ⟨(1 - cs + (a + H - 1)) % 2, (c2 - 1 + (a + H) + (1 - cs)) % 2, (c1 + a + (1 - cs)) % 2,
      (U - 1 + (a - 1) + (1 - cs)) % 2, by omega, by omega, by omega, by omega, by omega,
      ⟨fun h => ?_, fun _ => by omega⟩, by omega, by omega, by omega⟩
    exfalso; apply ho; exact ⟨h.1, by have := hae h.1; omega⟩

set_option maxHeartbeats 1000000 in
/-- The five pieces of the band above a part below succeed. -/
theorem bandMidPieces_some {n U V H a c1 c2 : ℕ} {s t : Cell} (hn : U + V < n) (hU : 20 ≤ U)
    (hs : (boxO U V).mem s) (ht : (boxO U V).mem t) (hc : Compat (boxO U V) s t)
    (hH4 : 4 ≤ H) (hHe : H % 2 = 0) (ha8 : max 8 ((U + 2) / 3) ≤ a) (hae : U % 2 = 1 → a % 2 = 0)
    (hV : a + H + 4 ≤ V) (hsr : a ≤ s.2 ∧ s.2 < a + H) (htr : a ≤ t.2 ∧ t.2 < a + H)
    (hsc : s.1 < c1) (hc12 : c1 + 4 ≤ c2) (htc : c2 ≤ t.1) (hc2U : c2 + 4 ≤ U) (hc1 : 4 ≤ c1)
    (hL : ShapeOK ⟨0, a, c1, H⟩) (hM : ShapeOK ⟨c1, a, c2 - c1, H⟩) (hR : ShapeOK ⟨c2, a, U - c2, H⟩)
    (hA : ShapeOK ⟨0, a + H, U, V - (a + H)⟩ ∨ 20 ≤ V - (a + H)) :
    ([0, 1].findSome? fun u => [0, 1].findSome? fun v => [0, 1].findSome? fun z =>
      [0, 1].findSome? fun y =>
        (onePath ⟨0, a, c1, H⟩ (u, a + H - 1) s).bind fun P1 =>
          (lsGo n ⟨0, a + H, U, V - (a + H)⟩ (u, a + H) (c2 - 1 - v, a + H)).bind fun P2 =>
            (cGo ⟨c1, a, c2 - c1, H⟩ (c2 - 1 - v, a + H - 1) (c1 + z, a)).bind fun P3 =>
              (lsGo n ⟨0, 0, U, a⟩ (U - 1 - y, a - 1) (c1 + z, a - 1)).bind fun P4 =>
                (onePath ⟨c2, a, U - c2, H⟩ (U - 1 - y, a) t).map fun P5 =>
                  P1.reverse ++ P2 ++ P3 ++ P4.reverse ++ P5).isSome := by
  obtain ⟨c1', c2'⟩ := hc
  obtain ⟨s1, s2⟩ := s
  obtain ⟨t1, t2⟩ := t
  simp only [boxO, Box.mem] at hs ht c1' c2'
  simp only [col] at c1' c2'
  simp only at hsr htr hsc htc ⊢
  have hDe : (U * a) % 2 = 0 := by
    rcases Nat.even_or_odd U with ⟨r, hr⟩ | ⟨r, hr⟩
    · have : U % 2 = 0 := by omega
      rw [Nat.mul_mod, this]; simp
    · have : a % 2 = 0 := hae (by omega)
      rw [Nat.mul_mod, this]; simp
  obtain ⟨u, v, z, y, hu1, hv1, hz1, hy1, huc, hAc, hzc, hyc, hrc⟩ :=
    bm_cols (V := V) (c1 := c1) (c2 := c2) hHe hae (by omega) (by omega) (by omega) (by omega)
      (Nat.mod_lt _ (by norm_num) : (s1 + s2) % 2 < 2) (Nat.mod_lt _ (by norm_num) : (t1 + t2) % 2 < 2)
      (by omega) (fun h1 h2 => by have := c1' ⟨h1, h2⟩; omega) c2'
  clear c1' c2'
  have g1 := onePath_complete (bm_left hL hHe hsr hsc hu1 huc)
  have g2 := lsGo_complete n _ _ _ (by dsimp only; omega) (bm_above hU hV hu1 hv1 (by omega) (by omega) hAc hA)
  have g3 := cGo_some (bm_mid hM hHe hc12 hv1 hz1 hzc)
  have g4 := lsGo_complete n _ _ _ (by dsimp only; omega) (bm_below hU ha8 hDe (by omega) hy1 hz1 rfl hyc)
  have g5 := onePath_complete (bm_right hR hHe htr htc (by omega) hy1 hrc)
  rw [List.findSome?_isSome_iff]; refine ⟨u, by simp; omega, ?_⟩
  rw [List.findSome?_isSome_iff]; refine ⟨v, by simp; omega, ?_⟩
  rw [List.findSome?_isSome_iff]; refine ⟨z, by simp; omega, ?_⟩
  rw [List.findSome?_isSome_iff]; refine ⟨y, by simp; omega, ?_⟩
  exact bind_isSome g1 (fun P1 _ => bind_isSome g2 (fun P2 _ => bind_isSome g3
    (fun P3 _ => bind_isSome g4 (fun P4 _ => map_isSome g5))))

end StGilbert.Long
