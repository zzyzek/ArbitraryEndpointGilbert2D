/-
SPDX-License-Identifier: CC0-1.0
Dedicated to the public domain under CC0 1.0 Universal.
-/
import StGilbert.OneComplete

/-!
# One interior end: completeness of the S steps, and the main theorem

The S rules succeed (`sRun_complete`; the colour bit of the zoom in
`sZoom_some`, of the U-turn in `sUturn_some`), and with `zCan_complete`
the induction on the fuel gives `onePath_complete` and `onePath_spec`.
-/

namespace StGilbert

/-! ## S steps succeed -/

theorem pickC_col01 {u y : ℕ} (hy : y ≤ 1) : pickC (u, 0) (u, 1) ((u + y) % 2) = (u, y) := by
  unfold pickC col; split_ifs with h <;> simp only at h <;> ext <;> simp only <;> omega

theorem pickC_row01 {v z : ℕ} (hz : z ≤ 1) : pickC (0, v) (1, v) ((z + v) % 2) = (z, v) := by
  unfold pickC col; split_ifs with h <;> simp only at h <;> ext <;> simp only <;> omega

theorem zb_facts {U V c r a : ℕ} (ha : a < 2) (hV : 2 ≤ V) :
    ∃ y1 y2 z2, zbG1 c a = (c, y1) ∧ y1 ≤ 1 ∧ (c + y1) % 2 = a ∧
      zbG2 U V c a = (c, y2) ∧ (y2 = V - 1 ∨ y2 = V - 2) ∧
      (((U - c) % 2 = 0 ∨ V % 2 = 0) → (c + y2) % 2 = 1 - a) ∧
      (¬((U - c) % 2 = 0 ∨ V % 2 = 0) → (c + y2) % 2 = a) ∧
      zbH2 U V c r a = (z2, r) ∧ z2 ≤ 1 ∧
      ((c % 2 = 0 ∨ (V - r) % 2 = 0) → (z2 + r) % 2 = 1 - (c - 1 + y2) % 2) ∧
      (¬(c % 2 = 0 ∨ (V - r) % 2 = 0) → (z2 + r) % 2 = (c - 1 + y2) % 2) := by
  have e1 := pickC_eq (c, 0) (c, 1) a
  have k1 : col (pickC (c, 0) (c, 1) a) = a := col_pickC (by unfold col; omega) ha
  have k2 : col (zbG2 U V c a) = (if evenB ⟨c, 0, U - c, V⟩ then 1 - a else a) :=
    col_pickC (by unfold col; omega) (by split_ifs <;> omega)
  have e2 := pickC_eq (c, V - 1) (c, V - 2) (if evenB ⟨c, 0, U - c, V⟩ then 1 - a else a)
  have k3 : col (zbH2 U V c r a) = (if evenB ⟨0, r, c, V - r⟩ then 1 - col (c - 1, (zbG2 U V c a).2)
      else col (c - 1, (zbG2 U V c a).2)) :=
    col_pickC (by unfold col; omega) (by split_ifs <;> have := col_lt (c - 1, (zbG2 U V c a).2) <;> omega)
  have e3 := pickC_eq (0, r) (1, r) (if evenB ⟨0, r, c, V - r⟩ then 1 - col (c - 1, (zbG2 U V c a).2)
      else col (c - 1, (zbG2 U V c a).2))
  change zbG2 U V c a = _ ∨ zbG2 U V c a = _ at e2
  change zbH2 U V c r a = _ ∨ zbH2 U V c r a = _ at e3
  simp only [evenB_iff] at k2 k3
  unfold zbG1
  obtain ⟨y1, hy1, hy1'⟩ : ∃ y1, pickC (c, 0) (c, 1) a = (c, y1) ∧ y1 ≤ 1 :=
    by rcases e1 with h | h <;> rw [h] <;> exact ⟨_, rfl, by omega⟩
  obtain ⟨y2, hy2, hy2'⟩ : ∃ y2, zbG2 U V c a = (c, y2) ∧ (y2 = V - 1 ∨ y2 = V - 2) :=
    by rcases e2 with h | h <;> rw [h] <;> exact ⟨_, rfl, by omega⟩
  obtain ⟨z2, hz2, hz2'⟩ : ∃ z2, zbH2 U V c r a = (z2, r) ∧ z2 ≤ 1 :=
    by rcases e3 with h | h <;> rw [h] <;> exact ⟨_, rfl, by omega⟩
  rw [hy1] at k1
  rw [hy2] at k2 k3
  rw [hz2] at k3
  simp only [col] at k1 k2 k3
  refine ⟨y1, y2, z2, hy1, hy1', k1, hy2, hy2', fun h => ?_, fun h => ?_, hz2, hz2', fun h => ?_, fun h => ?_⟩
  · simpa only [h, ↓reduceIte] using k2
  · simpa only [h, ↓reduceIte] using k2
  · simpa only [h, ↓reduceIte] using k3
  · simpa only [h, ↓reduceIte] using k3

theorem LA.eq_of_shape {l l' : LA} (h : l.shape = l'.shape) :
    (l = .H ∧ l' = .H) ∨ (l = .V ∧ l' = .V) ∨ (∃ b b', l = .leaf b ∧ l' = .leaf b') ∨ (l = .bad ∧ l' = .bad) := by
  cases l <;> cases l' <;> simp_all [LA.shape]

/-- The geometric Z invariant of the quadrant of an S zoom. -/
theorem zoom_geo {U V c r : ℕ} {pi x : Cell} (h : InvSc U V pi x) (hv : sValid U V pi x (.zoom c r)) :
    ZGeo c r pi x := by
  obtain ⟨hs, hp, hx1, hx2, hne, ⟨c1, c2⟩⟩ := h
  simp only [sValid] at hv
  obtain ⟨ha, hb, hq, -, -, he, -, k1, k2, k3, k4⟩ := hv
  refine ⟨hq, he, hp, ha, hb, hne, k1, k2, k3, k4, fun hc => ?_⟩
  obtain ⟨p1, p2⟩ := pi
  simp only [col, boxO] at c1 c2 hc hp ⊢
  have hodd : U % 2 = 1 ∧ V % 2 = 1 := by by_contra hh; exact c2 hh hc.symm
  have := c1 hodd
  ext <;> simp only <;> omega


/-- Colours of the S zoom cells, even area (both corner jobs even). -/
theorem zoomCols_even {U V c r a y1 y2 z2 : ℕ} (hc : 4 ≤ c) (hr : 4 ≤ r) (ha : a < 2)
    (h1 : (c + y1) % 2 = a) (h2 : (c + y2) % 2 = 1 - a) (h3 : (z2 + r) % 2 = 1 - (c - 1 + y2) % 2)
    (hRi : (U - c) % 2 = 0 ∨ V % 2 = 0) (hTL : c % 2 = 0 ∨ (V - r) % 2 = 0) :
    Compat ⟨c, 0, U - c, V⟩ (c, y1) (c, y2) ∧ Compat ⟨0, r, c, V - r⟩ (c - 1, y2) (z2, r) ∧
      (c - 1 + y1) % 2 = 1 - a ∧ (z2 + (r - 1)) % 2 = a := by
  refine ⟨⟨fun hh => ?_, fun _ => ?_⟩, ⟨fun hh => ?_, fun _ => ?_⟩, ?_, ?_⟩ <;>
    (try simp only [col] at *) <;> omega

/-- Colours of the S zoom cells for bit 0, odd area. -/
theorem zoomCols_odd {U V c r y1 y2 z2 : ℕ} (hc : 4 ≤ c) (hr : 4 ≤ r) (hU : U % 2 = 1) (hV : V % 2 = 1)
    (hq : c % 2 = 0 ∨ r % 2 = 0) (h1 : (c + y1) % 2 = 0)
    (ke : ((U - c) % 2 = 0 ∨ V % 2 = 0) → (c + y2) % 2 = 1 - 0)
    (ko : ¬((U - c) % 2 = 0 ∨ V % 2 = 0) → (c + y2) % 2 = 0)
    (te : (c % 2 = 0 ∨ (V - r) % 2 = 0) → (z2 + r) % 2 = 1 - (c - 1 + y2) % 2)
    (tO : ¬(c % 2 = 0 ∨ (V - r) % 2 = 0) → (z2 + r) % 2 = (c - 1 + y2) % 2) (hcU : c < U) (hrV : r < V) :
    Compat ⟨c, 0, U - c, V⟩ (c, y1) (c, y2) ∧ Compat ⟨0, r, c, V - r⟩ (c - 1, y2) (z2, r) ∧
      (c - 1 + y1) % 2 = 1 ∧ (z2 + (r - 1)) % 2 = 1 := by
  rcases Nat.mod_two_eq_zero_or_one c with hc2 | hc2
  · have e2 := ko (by omega)
    have e3 := te (Or.inl hc2)
    refine ⟨⟨fun _ => ?_, fun hh => ?_⟩, ⟨fun hh => ?_, fun _ => ?_⟩, ?_, ?_⟩ <;>
      (try simp only [col] at *) <;> omega
  · have e2 := ke (by omega)
    have e3 := tO (by omega)
    refine ⟨⟨fun hh => ?_, fun _ => ?_⟩, ⟨fun _ => ?_, fun hh => ?_⟩, ?_, ?_⟩ <;>
      (try simp only [col] at *) <;> omega

section
variable {go : Box → Cell → Cell → Option (List Cell)}
  {goZ : Box → Cell → Cell → Cell → Cell → Option ZRes}

/-- A colour bit of the S zoom succeeds when its corner jobs are compatible
and its quadrant's look-ahead fits. -/
theorem zoomKey {n U V c r a y1 y2 z2 : ℕ} {pi x : Cell}
    (hgoZ : ∀ w h p y e1 e2, InvZ n w h p y e1 e2 → w + h < U + V → (goZ ⟨0, 0, w, h⟩ p y e1 e2).isSome)
    (gZ : ZGeo c r pi x) (hc : 4 ≤ c) (hr : 4 ≤ r) (hcU : c + 4 ≤ U) (hrV : r + 4 ≤ V)
    (sR : ShapeOK ⟨c, 0, U - c, V⟩) (sT : ShapeOK ⟨0, r, c, V - r⟩)
    (hg1 : zbG1 c a = (c, y1)) (hy1 : y1 ≤ 1) (hg2 : zbG2 U V c a = (c, y2)) (hy2 : y2 = V - 1 ∨ y2 = V - 2)
    (hh2 : zbH2 U V c r a = (z2, r)) (hz2 : z2 ≤ 1)
    (cR : Compat ⟨c, 0, U - c, V⟩ (c, y1) (c, y2)) (cT : Compat ⟨0, r, c, V - r⟩ (c - 1, y2) (z2, r))
    (hf : (laO n c r pi x (col (c - 1, y1)) (col (z2, r - 1))).fits pi x (c - 1, y1) (z2, r - 1)) :
    (sZoomBit goZ U V pi x c r a).isSome := by
  unfold sZoomBit
  rw [hg1, hg2, hh2]
  refine bind_isSome (cGo_some ⟨sR, cR, (false, false), (false, true), by decide, ?_, ?_⟩)
    (fun PR _ => bind_isSome (cGo_some ⟨sT, cT, (true, true), (false, false), by decide, ?_, ?_⟩)
      (fun PT _ => map_isSome (hgoZ _ _ _ _ _ _ ⟨gZ, ?_, ?_, hf⟩ (by omega))))
  · simp only [NearC, Box.mem, cond]; omega
  · simp only [NearC, Box.mem, cond]; omega
  · simp only [NearC, Box.mem, cond]; omega
  · simp only [NearC, Box.mem, cond]; omega
  · show (c - 1, y1) = pickC (c - 1, 0) (c - 1, 1) (col (c - 1, y1))
    exact (pickC_col01 hy1).symm
  · show (z2, r - 1) = pickC (0, r - 1) (1, r - 1) (col (z2, r - 1))
    exact (pickC_row01 hz2).symm

set_option maxHeartbeats 1000000 in
/-- The S zoom succeeds for some colour bit. -/
theorem sZoom_some {n U V c r : ℕ} {pi x : Cell}
    (hgoZ : ∀ w h p y e1 e2, InvZ n w h p y e1 e2 → w + h < U + V → (goZ ⟨0, 0, w, h⟩ p y e1 e2).isSome)
    (hn : U + V ≤ n + 1) (h : InvSc U V pi x) (hv : sValid U V pi x (.zoom c r)) :
    ∃ a < 2, (sZoomBit goZ U V pi x c r a).isSome := by
  have gZ := zoom_geo h hv
  obtain ⟨hs, -, -, -, -, ⟨c1, c2⟩⟩ := h
  have hv' := hv
  simp only [sValid, ShapeOK, evenB_iff, boxO] at hv' hs
  obtain ⟨-, -, ⟨q1, q2, -, -⟩, sR, sT, hq, hev, -⟩ := hv'
  have sR' : ShapeOK ⟨c, 0, U - c, V⟩ := sR
  have sT' : ShapeOK ⟨0, r, c, V - r⟩ := sT
  obtain ⟨r1, r2, r3, r4⟩ := sR
  obtain ⟨t1, t2, t3, t4⟩ := sT
  have hc4 : 4 ≤ c := q1
  have hr4 : 4 ≤ r := q2
  have hcU : c + 4 ≤ U := by clear * - r1; omega
  have hrV : r + 4 ≤ V := by clear * - t2; omega
  have hV2 : 2 ≤ V := by clear * - hrV; omega
  clear q1 q2 r1 r2 r3 r4 t1 t2 t3 t4 hs
  obtain ⟨y10, y20, z20, g10, hy10, cg10, g20, hy20, ke0, ko0, h20, hz20, te0, to0⟩ :=
    zb_facts (U := U) (V := V) (c := c) (r := r) (a := 0) (by decide) hV2
  obtain ⟨y11, y21, z21, g11, hy11, cg11, g21, hy21, ke1, ko1, h21, hz21, te1, to1⟩ :=
    zb_facts (U := U) (V := V) (c := c) (r := r) (a := 1) (by decide) hV2
  have hcrn : c + r ≤ n := by clear * - hcU hrV hn; omega
  have hnb := laO_notbad n c r pi x (col (c - 1, y10)) (col (z20, r - 1)) gZ hcrn
  have hsh := laO_shape n c r pi x (col (c - 1, y10)) (col (z20, r - 1)) (col (c - 1, y11)) (col (z21, r - 1))
  have hcp := col_lt pi
  have hcx := col_lt x
  have leafCase : ∀ b0 b1, laO n c r pi x (col (c - 1, y10)) (col (z20, r - 1)) = .leaf b0 →
      laO n c r pi x (col (c - 1, y11)) (col (z21, r - 1)) = .leaf b1 →
      ∃ k, LeafOK pi x k ∧ LeafAt k (col (c - 1, y10)) (col (z20, r - 1)) b0 ∧
        LeafAt k (col (c - 1, y11)) (col (z21, r - 1)) b1 := by
    intro b0 b1 e0 e1
    obtain ⟨k, hk, hk0⟩ := laO_leaf n c r pi x _ _ b0 e0
    obtain ⟨k', hk', hk1⟩ := laO_leaf n c r pi x _ _ b1 e1
    rw [hk] at hk'
    cases hk'
    exact ⟨k, laKey_req n c r pi x k gZ hk, hk0, hk1⟩
  by_cases hB : U % 2 = 0 ∨ V % 2 = 0
  · -- Even area: both bits are compatible; the look-ahead picks the bit.
    have hE := hev hB
    have hxp : col x = 1 - col pi := by
      have := c2 (by simp only [boxO]; clear * - hB; omega); clear * - this hcp hcx; omega
    obtain ⟨cR0, cT0, k10, k20⟩ := zoomCols_even (U := U) (V := V) (a := 0) hc4 hr4 (by decide)
      cg10 (ke0 hE.1) (te0 hE.2) hE.1 hE.2
    obtain ⟨cR1, cT1, k11, k21⟩ := zoomCols_even (U := U) (V := V) (a := 1) hc4 hr4 (by decide)
      cg11 (ke1 hE.1) (te1 hE.2) hE.1 hE.2
    have d10 : col (c - 1, y10) = 1 := k10
    have d20 : col (z20, r - 1) = 0 := k20
    have d11 : col (c - 1, y11) = 0 := k11
    have d21 : col (z21, r - 1) = 1 := k21
    have run0 := zoomKey hgoZ gZ hc4 hr4 hcU hrV sR' sT' g10 hy10 g20 hy20 h20 hz20 cR0 cT0
    have run1 := zoomKey hgoZ gZ hc4 hr4 hcU hrV sR' sT' g11 hy11 g21 hy21 h21 hz21 cR1 cT1
    rw [d10, d20] at run0 hnb hsh leafCase
    rw [d11, d21] at run1 hsh leafCase
    have hp01 : col pi = 0 ∨ col pi = 1 := by clear * - hcp; omega
    rcases LA.eq_of_shape hsh with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨b0, b1, h0, h1⟩ | ⟨h0, -⟩
    · rcases hp01 with hp | hp
      · exact ⟨0, by decide, run0 (by rw [h0]; simp only [LA.fits, d10, d20, hxp, hp]; decide)⟩
      · exact ⟨1, by decide, run1 (by rw [h1]; simp only [LA.fits, d11, d21, hxp, hp]; decide)⟩
    · rcases hp01 with hp | hp
      · exact ⟨1, by decide, run1 (by rw [h1]; simp only [LA.fits, d11, d21, hxp, hp]; decide)⟩
      · exact ⟨0, by decide, run0 (by rw [h0]; simp only [LA.fits, d10, d20, hxp, hp]; decide)⟩
    · obtain ⟨⟨U', V', pi', x', σ⟩, ⟨gk, hVU', hzl, hcp', hcx'⟩, l0, l1⟩ := leafCase b0 b1 h0 h1
      obtain ⟨d, hd, hdl⟩ := leaf_table_opp gk hVU' hzl
      have hne' : col x' ≠ col pi' := by
        simp only at hcp' hcx'; rw [hcp', hcx', hxp]; clear * - hcp; omega
      have hzp : zPorts true U' V' pi' x' d = (pR U' d, pT V' (1 - d)) := by
        simp only [zPorts, hne', ↓reduceIte, pR, pT]
      rw [hzp] at hdl
      simp only [LeafAt] at l0 l1
      have hd01 : d = 0 ∨ d = 1 := by clear * - hd; omega
      cases σ <;> simp only [Bool.false_eq_true, ↓reduceIte] at l0 l1
      · rcases hd01 with rfl | rfl
        · exact ⟨1, by decide, run1 (by rw [h1]; simp only [LA.fits]; rw [l1]; simpa using hdl)⟩
        · exact ⟨0, by decide, run0 (by rw [h0]; simp only [LA.fits]; rw [l0]; simpa using hdl)⟩
      · rcases hd01 with rfl | rfl
        · exact ⟨0, by decide, run0 (by rw [h0]; simp only [LA.fits]; rw [l0]; simpa using hdl)⟩
        · exact ⟨1, by decide, run1 (by rw [h1]; simp only [LA.fits]; rw [l1]; simpa using hdl)⟩
    · exact absurd h0 hnb
  · -- Odd area: bit 0 is compatible and fits every look-ahead value.
    have hodd : U % 2 = 1 ∧ V % 2 = 1 := by clear * - hB; omega
    have hpc := c1 hodd
    simp only [boxO] at hpc
    have hp0 : col pi = 0 := hpc.1
    have hx0 : col x = 0 := hpc.2
    obtain ⟨cR0, cT0, k10, k20⟩ := zoomCols_odd (U := U) (V := V) hc4 hr4 hodd.1 hodd.2 hq
      cg10 ke0 ko0 te0 to0 (by clear * - hcU; omega) (by clear * - hrV; omega)
    have d10 : col (c - 1, y10) = 1 := k10
    have d20 : col (z20, r - 1) = 1 := k20
    have run0 := zoomKey hgoZ gZ hc4 hr4 hcU hrV sR' sT' g10 hy10 g20 hy20 h20 hz20 cR0 cT0
    rw [d10, d20] at run0 hnb hsh leafCase
    refine ⟨0, by decide, run0 ?_⟩
    cases hL : laO n c r pi x 1 1 with
    | H => simp only [LA.fits, d10, d20, hp0, hx0]; decide
    | V => simp only [LA.fits, d10, d20, hp0, hx0]; decide
    | leaf b0 =>
      rw [hL] at hsh
      obtain ⟨b1, h1⟩ : ∃ b1, laO n c r pi x (col (c - 1, y11)) (col (z21, r - 1)) = .leaf b1 := by
        rcases LA.eq_of_shape hsh with ⟨e, -⟩ | ⟨e, -⟩ | ⟨b, b', -, e'⟩ | ⟨e, -⟩
        · cases e
        · cases e
        · exact ⟨b', e'⟩
        · cases e
      obtain ⟨⟨U', V', pi', x', σ⟩, ⟨gk, hVU', hzl, hcp', hcx'⟩, l0, -⟩ := leafCase b0 b1 hL h1
      obtain ⟨d, hd, hdl⟩ := leaf_table_opp gk hVU' hzl
      have hzp : zPorts true U' V' pi' x' d = (pR U' 1, pT V' 1) := by
        simp only at hcp' hcx'
        have e1 : col x' = col pi' := by rw [hcp', hcx', hp0, hx0]
        have e2 : 1 - col pi' = 1 := by rw [hcp', hp0]
        simp only [zPorts, e1, ↓reduceIte, e2, pR, pT]
      rw [hzp] at hdl
      simp only [LeafAt] at l0
      simp only [LA.fits]
      cases σ <;> simp only [Bool.false_eq_true, ↓reduceIte] at l0 <;> rw [l0] <;> exact hdl
    | bad => exact absurd hL hnb

theorem pickC_colTop {u V y : ℕ} (hV : 2 ≤ V) (hy : y = V - 1 ∨ y = V - 2) :
    pickC (u, V - 1) (u, V - 2) ((u + y) % 2) = (u, y) := by
  unfold pickC col; split_ifs with h <;> simp only at h <;> ext <;> simp only <;> omega

/-- The U-turn succeeds for some colour bit. -/
theorem sUturn_some {U V c : ℕ} {pi x : Cell} (h : InvSc U V pi x) (hv : sValid U V pi x (.uturn c)) :
    ∃ a < 2, (sUturnBit U V pi x c a).isSome := by
  obtain ⟨hs, hp, hx1, hx2, hne, ⟨c1, c2⟩⟩ := h
  have hv' := hv
  simp only [sValid, ShapeOK, evenB_iff, boxO] at hv' hs
  obtain ⟨ha, hzl, ⟨l1, l2, l3, l4⟩, ⟨r1, r2, r3, r4⟩, hev, hR, k1, k2, k3, k4⟩ := hv'
  -- The leaf table for the U-turn arrangement on `c × V`.
  have hc8 : c ≤ 8 ∧ V ≤ 8 := by unfold zLeaf at hzl; omega
  have hmem : (c, V) ∈ zLeafShapes false := by
    unfold zLeafShapes
    simp only [List.mem_filter, List.mem_flatMap, List.mem_range, List.mem_map, decide_eq_true_eq]
    exact ⟨⟨c, by omega, V, by omega, rfl⟩, l1, l2, by simpa [evenB_iff, boxO] using hev, hzl,
      fun h => absurd h (by decide)⟩
  have hok := zLeafOK_same
  simp only [List.all_eq_true] at hok
  have hok' := hok _ hmem
  unfold zLeafOK at hok'
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    List.any_eq_true] at hok'
  have hpi : pi ∈ zPiCells := by
    obtain ⟨p1, p2⟩ := pi
    simp only at hp
    unfold zPiCells
    rcases (show (p1 = 0 ∧ p2 = 0) ∨ (p1 = 1 ∧ p2 = 0) ∨ (p1 = 0 ∧ p2 = 1) by omega) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  have hx : x ∈ zCellsUV c V := by
    unfold zCellsUV; simp only [List.mem_flatMap, List.mem_range, List.mem_map]
    exact ⟨x.2, hx2, x.1, ha, rfl⟩
  have hcls : col x = col pi → pi = (0, 0) := by
    intro hc
    obtain ⟨p1, p2⟩ := pi
    simp only [col, boxO] at c1 c2 hc hp ⊢
    have hodd : U % 2 = 1 ∧ V % 2 = 1 := by by_contra hh; exact c2 hh hc.symm
    have := c1 hodd
    ext <;> simp only <;> omega
  obtain ⟨d, hd, hdl⟩ : ∃ d < 2,
      (zLeafT false c V pi x (zPorts false c V pi x d).1 (zPorts false c V pi x d).2).isSome := by
    rcases hok' pi hpi x hx with hh | ⟨d, hd, hs'⟩
    · simp only [zLeafReq, zCand2, Bool.false_eq_true, ↓reduceIte, ne_eq, not_and, not_imp] at hh
      have := hh hne k1 k2 k3 k4
      exact absurd (hcls this.1) this.2
    · exact ⟨d, by simp at hd; omega, hs'⟩
  obtain ⟨y10, y20, z20, g10, hy10, cg10, g20, hy20, ke0, ko0, -, -, -, -⟩ :=
    zb_facts (U := U) (V := V) (c := c) (r := 0) (a := 0) (by omega) (by omega)
  obtain ⟨y11, y21, z21, g11, hy11, cg11, g21, hy21, ke1, ko1, -, -, -, -⟩ :=
    zb_facts (U := U) (V := V) (c := c) (r := 0) (a := 1) (by omega) (by omega)
  -- A bit succeeds when its corner job is compatible and its ports are the table's.
  have key : ∀ a < 2, ∀ y1 y2, zbG1 c a = (c, y1) → y1 ≤ 1 → zbG2 U V c a = (c, y2) →
      (y2 = V - 1 ∨ y2 = V - 2) → Compat ⟨c, 0, U - c, V⟩ (c, y1) (c, y2) →
      zPorts false c V pi x d = ((c - 1, y1), (c - 1, y2)) → (sUturnBit U V pi x c a).isSome := by
    intro a _ y1 y2 hg1 hy1 hg2 hy2 cR hz
    unfold sUturnBit
    rw [hg1, hg2]
    refine bind_isSome (cGo_some ⟨by simp only [ShapeOK]; omega, cR, (false, false), (false, true),
      by decide, ?_, ?_⟩) (fun PR _ => map_isSome ?_)
    · simp only [NearC, Box.mem, cond]; omega
    · simp only [NearC, Box.mem, cond]; omega
    · rw [hz] at hdl; exact hdl
  have hz : ∀ y1 y2, y1 ≤ 1 → (y2 = V - 1 ∨ y2 = V - 2) → ∀ k1 k2,
      zPorts false c V pi x d = (pickC (c - 1, 0) (c - 1, 1) k1, pickC (c - 1, V - 1) (c - 1, V - 2) k2) →
      k1 = (c - 1 + y1) % 2 → k2 = (c - 1 + y2) % 2 →
      zPorts false c V pi x d = ((c - 1, y1), (c - 1, y2)) := by
    intro y1 y2 hy1 hy2 k1 k2 hzp hk1 hk2
    rw [hzp, hk1, hk2, pickC_col01 hy1, pickC_colTop (by omega) hy2]
  obtain ⟨p1, p2⟩ := pi
  obtain ⟨xa, xb⟩ := x
  simp only [col, boxO] at c1 c2 hcls
  simp only at hp hx1 hx2 ha
  by_cases hB : U % 2 = 0 ∨ V % 2 = 0
  · have hRe := hR hB
    have hcx : (p1 + p2) % 2 ≠ (xa + xb) % 2 := c2 (by omega)
    have zp : zPorts false c V (p1, p2) (xa, xb) d =
        (pickC (c - 1, 0) (c - 1, 1) d, pickC (c - 1, V - 1) (c - 1, V - 2) (1 - d)) := by
      simp only [zPorts, col, (show ¬ (xa + xb) % 2 = (p1 + p2) % 2 by omega), ↓reduceIte, Bool.false_eq_true]
    have e0 := ke0 hRe
    have e1 := ke1 hRe
    rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl
    · exact ⟨1, by omega, key 1 (by omega) y11 y21 g11 hy11 g21 hy21
        ⟨fun hh => by simp only at hh; omega, fun _ => by simp only [col]; omega⟩
        (hz _ _ hy11 hy21 _ _ zp (by omega) (by omega))⟩
    · exact ⟨0, by omega, key 0 (by omega) y10 y20 g10 hy10 g20 hy20
        ⟨fun hh => by simp only at hh; omega, fun _ => by simp only [col]; omega⟩
        (hz _ _ hy10 hy20 _ _ zp (by omega) (by omega))⟩
  · have hodd : U % 2 = 1 ∧ V % 2 = 1 := by omega
    have hpc := c1 hodd
    have hRo : ¬ ((U - c) % 2 = 0 ∨ V % 2 = 0) := by omega
    have zp : zPorts false c V (p1, p2) (xa, xb) d =
        (pickC (c - 1, 0) (c - 1, 1) 1, pickC (c - 1, V - 1) (c - 1, V - 2) 1) := by
      have h1 : (xa + xb) % 2 = (p1 + p2) % 2 := by omega
      have h2 : 1 - (p1 + p2) % 2 = 1 := by omega
      simp only [zPorts, col, h1, h2, ↓reduceIte, Bool.false_eq_true]
    have := ko0 hRo
    exact ⟨0, by omega, key 0 (by omega) y10 y20 g10 hy10 g20 hy20
      ⟨fun _ => by simp only [col]; omega, fun hh => by simp only at hh; omega⟩
      (hz _ _ hy10 hy20 _ _ zp (by omega) (by omega))⟩

/-- Parameters of the candidates. -/
def sParam (W : ℕ) : SStep → Prop
  | .sep _ j => j = 0 ∨ j = 1 ∨ j = W - 1 ∨ j = W - 2
  | .lsplit _ _ a b => a ≤ 1 ∧ b ≤ 1
  | _ => True

theorem sParam_of {U V : ℕ} {o : Bool} {s : SStep} (h : (o, s) ∈ sCands U V) :
    sParam (if o then U else V) s := by
  unfold sCands at h
  simp only [List.mem_append, List.mem_map, Prod.mk.injEq] at h
  rcases h with (((((((((⟨s', h1, h2⟩ | ⟨s', h1, h2⟩) | ⟨s', h1, h2⟩) | ⟨s', h1, h2⟩) | ⟨s', h1, h2⟩) |
    ⟨s', h1, h2⟩) | ⟨s', h1, h2⟩) | ⟨s', h1, h2⟩) | ⟨s', h1, h2⟩) | ⟨s', h1, h2⟩) <;>
    obtain ⟨rfl, rfl⟩ := h2 <;>
    simp only [sepC, zoomC, lsplitC, uturnC, List.mem_flatMap, List.mem_map, List.mem_cons,
      List.not_mem_nil, or_false, List.mem_filter, List.mem_range] at h1 <;>
    simp only [Bool.false_eq_true, ↓reduceIte] <;>
    first
    | (obtain ⟨c, -, j, hj, rfl⟩ := h1; simp only [sParam]; omega)
    | (obtain ⟨c, -, r, -, ab, hab, rfl⟩ := h1; simp only [sParam]; rcases hab with rfl | rfl | rfl | rfl <;> simp)
    | (obtain ⟨c, -, r, -, rfl⟩ := h1; simp [sParam])

/-- A valid S step on the canonical frame succeeds. -/
theorem sRun_complete {n U V : ℕ} {pi x : Cell} {s : SStep}
    (hgo : ∀ B p y, InvS B p y → B.w + B.h < U + V → (go B p y).isSome)
    (hgoZ : ∀ w h p y e1 e2, InvZ n w h p y e1 e2 → w + h < U + V → (goZ ⟨0, 0, w, h⟩ p y e1 e2).isSome)
    (hn : U + V ≤ n + 1) (h : InvSc U V pi x) (hv : sValid U V pi x s) (hpar : sParam V s) :
    (sRun go goZ U V pi x s).isSome := by
  have h0 := h
  obtain ⟨hs, hp, hx1, hx2, hne, hc⟩ := h0
  simp only [ShapeOK, boxO] at hs
  cases s with
  | sep c j =>
    have hv' := hv
    simp only [sValid, ShapeOK] at hv'
    obtain ⟨h1, ⟨q1, q2, q3, q4⟩, ⟨r1, r2, r3, r4⟩, hjx, cL, cR⟩ := hv'
    simp only [sParam] at hpar
    have step : ∀ t : Bool, NearC ⟨0, 0, c, V⟩ (true, t) (c - 1, j) → NearC ⟨c, 0, U - c, V⟩ (false, t) (c, j) →
        (sRun go goZ U V pi x (.sep c j)).isSome := by
      intro t n1 n2
      unfold sRun
      exact bind_isSome (cGo_some ⟨by simp only [ShapeOK]; omega, cL, (false, false), (true, t), by simp,
        by simp only [NearC, Box.mem, cond]; omega, n1⟩) (fun P _ => map_isSome (hgo _ _ _
        ⟨by simp only [ShapeOK]; omega, by simp only [Box.mem]; omega, Ne.symm hjx, cR, (false, t), n2⟩
        (by simp only; omega)))
    rcases hpar with rfl | rfl | rfl | rfl
    · exact step false (by simp only [NearC, Box.mem, cond]; omega) (by simp only [NearC, Box.mem, cond]; omega)
    · exact step false (by simp only [NearC, Box.mem, cond]; omega) (by simp only [NearC, Box.mem, cond]; omega)
    · exact step true (by simp only [NearC, Box.mem, cond]; omega) (by simp only [NearC, Box.mem, cond]; omega)
    · exact step true (by simp only [NearC, Box.mem, cond]; omega) (by simp only [NearC, Box.mem, cond]; omega)
  | zoom c r =>
    obtain ⟨a, ha, hsome⟩ := sZoom_some hgoZ hn h hv
    unfold sRun
    apply orElse_isSome
    rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl
    · exact Or.inl hsome
    · exact Or.inr hsome
  | lsplit c r a b =>
    have hv' := hv
    simp only [sValid, ShapeOK] at hv'
    obtain ⟨h1, h2, ⟨q1, q2, q3, q4⟩, ⟨r1, r2, r3, r4⟩, ⟨t1, t2, t3, t4⟩, hhx, cQ, cR, cT⟩ := hv'
    simp only [sParam] at hpar
    unfold sRun
    refine bind_isSome (cGo_some ⟨by simp only [ShapeOK]; omega, cQ, (false, false), (true, false),
      by decide, ?_, ?_⟩) (fun P1 _ => bind_isSome (cGo_some ⟨by simp only [ShapeOK]; omega, cR,
      (false, false), (false, true), by decide, ?_, ?_⟩) (fun P2 _ => map_isSome (hgo _ _ _
      ⟨by simp only [ShapeOK]; omega, ?_, Ne.symm hhx, cT, (true, true), ?_⟩ (by simp only; omega))))
    · simp only [NearC, Box.mem, cond]; omega
    · simp only [NearC, Box.mem, cond]; omega
    · simp only [NearC, Box.mem, cond]; omega
    · simp only [NearC, Box.mem, cond]; omega
    · simp only [Box.mem]; omega
    · simp only [NearC, Box.mem, cond]; omega
  | uturn c =>
    obtain ⟨a, ha, hsome⟩ := sUturn_some h hv
    unfold sRun
    apply orElse_isSome
    rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl
    · exact Or.inl hsome
    · exact Or.inr hsome

theorem InvSc.swap {U V : ℕ} {pi x : Cell} (h : InvSc U V pi x) : InvSc V U pi.swap x.swap := by
  obtain ⟨⟨s1, s2, s3, s4⟩, hp, hx1, hx2, hne, hc⟩ := h
  refine ⟨⟨s2, s1, s4, s3⟩, by simpa [Nat.add_comm] using hp, by simpa using hx2, by simpa using hx1,
    fun he => hne (Prod.swap_injective he), compat_swap hc⟩

/-- An S step on the canonical frame succeeds. -/
theorem sCan_complete {n U V : ℕ} {pi x : Cell}
    (hgo : ∀ B p y, InvS B p y → B.w + B.h < U + V → (go B p y).isSome)
    (hgoZ : ∀ w h p y e1 e2, InvZ n w h p y e1 e2 → w + h < U + V → (goZ ⟨0, 0, w, h⟩ p y e1 e2).isSome)
    (hn : U + V ≤ n + 1) (h : InvSc U V pi x) : (sCan go goZ U V pi x).isSome := by
  unfold sCan
  split_ifs with hl
  · exact leafG_boxO h hl
  · obtain ⟨⟨o, s⟩, hos, hv⟩ := sPlan_some h hl
    have hmem : (o, s) ∈ sCands U V := mem_sCandsOrd.1 (List.mem_of_find?_eq_some hos)
    have hpar := sParam_of hmem
    rw [hos]
    cases o with
    | false =>
      simp only [sValidO, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hv hpar
      exact sRun_complete hgo hgoZ hn h hv hpar
    | true =>
      simp only [sValidO, ↓reduceIte, decide_eq_true_eq] at hv hpar
      exact map_isSome (sRun_complete (U := V) (V := U)
        (fun B p y hi hs => hgo B p y hi (by omega))
        (fun w h p y e1 e2 hi hs => hgoZ w h p y e1 e2 hi (by omega)) (by omega) h.swap hv hpar)

end

/-! ## The construction succeeds -/

theorem nearK_origin {w h : ℕ} {pi : Cell} (hp : pi.1 + pi.2 ≤ 1) (hw : 2 ≤ w) (hh : 2 ≤ h) :
    nearK ⟨0, 0, w, h⟩ pi = some (false, false) := by
  unfold nearK
  rw [List.find?_cons_of_pos]
  show decide (NearC ⟨0, 0, w, h⟩ (false, false) pi) = true
  rw [decide_eq_true_iff]
  simp only [NearC, Box.mem, cond]
  omega

theorem ffr_origin {w h : ℕ} (sw : Bool) (p : Cell) :
    ffr ⟨0, 0, w, h⟩ (false, false) sw p = if sw then p.swap else p := by
  cases sw <;> simp [ffr, Prod.swap]

theorem fU_origin {w h : ℕ} (sw : Bool) : fU ⟨0, 0, w, h⟩ sw = if sw then h else w := rfl
theorem fV_origin {w h : ℕ} (sw : Bool) : fV ⟨0, 0, w, h⟩ sw = if sw then w else h := rfl

theorem pT_swap (h c : ℕ) : (pT h c).swap = pR h c := by
  unfold pT pR pickC; split_ifs with h1 h2 h2 <;> simp_all [col]

theorem pR_swap (w c : ℕ) : (pR w c).swap = pT w c := by
  unfold pT pR pickC; split_ifs with h1 h2 h2 <;> simp_all [col]

theorem LA.fits_unflip {l : LA} {pi x e1 e2 : Cell} (h : l.flip.fits pi x e1 e2) :
    l.fits pi.swap x.swap e2.swap e1.swap := by
  cases l <;> simp only [LA.flip, LA.fits, col_swap] at h ⊢ <;> exact h

theorem gen1_complete : ∀ n,
    (∀ B pi x, InvS B pi x → B.w + B.h ≤ n → (sGo n B pi x).isSome) ∧
    (∀ w h pi x e1 e2, InvZ n w h pi x e1 e2 → w + h ≤ n → (zGo n ⟨0, 0, w, h⟩ pi x e1 e2).isSome)
  | 0 => by
    refine ⟨fun B pi x hI hn => ?_, fun w h pi x e1 e2 hI hn => ?_⟩
    · obtain ⟨⟨s1, s2, -, -⟩, -⟩ := hI; omega
    · have := hI.1.size; omega
  | n + 1 => by
    obtain ⟨ihS, ihZ⟩ := gen1_complete n
    refine ⟨fun B pi x hI hn => ?_, fun w h pi x e1 e2 hI hn => ?_⟩
    · show (sStep (sGo n) (zGo n) B pi x).isSome
      unfold sStep
      have hx := hI.2.1
      simp only [hx, not_true_eq_false, ↓reduceIte]
      by_cases hinv : Inv1 B pi x
      · simp [hinv]
      · simp only [hinv, ↓reduceIte]
        obtain ⟨k, hk, hkN⟩ := nearK_complete hI.2.2.2.2
        rw [hk]
        exact map_isSome (sCan_complete (n := n) (fun B' p y hi hs => ihS B' p y hi (by omega))
          (fun w h p y e1 e2 hi hs => ihZ w h p y e1 e2 hi (by omega)) hn (hI.frame hkN))
    · show (zStep (sGo n) (zGo n) ⟨0, 0, w, h⟩ pi x e1 e2).isSome
      obtain ⟨g, h1, h2, hf⟩ := hI
      have g0 := g
      obtain ⟨⟨s1, s2, s3, s4⟩, he, hp, hx1, hx2, hne, k1, k2, k3, k4, hc⟩ := g0
      simp only [boxO] at s1 s2 s3 s4
      have m1 := pR_mem w (col e1)
      have m2 := pT_mem h (col e2)
      rw [← h1] at m1
      rw [← h2] at m2
      have hmem : (⟨0, 0, w, h⟩ : Box).mem x ∧ (⟨0, 0, w, h⟩ : Box).mem e1 ∧ (⟨0, 0, w, h⟩ : Box).mem e2 := by
        refine ⟨?_, ?_, ?_⟩
        · simp only [Box.mem]; omega
        · rcases m1 with e | e <;> rw [e] <;> simp only [Box.mem] <;> omega
        · rcases m2 with e | e <;> rw [e] <;> simp only [Box.mem] <;> omega
      unfold zStep
      simp only [hmem, and_self, not_true_eq_false, ↓reduceIte]
      rw [nearK_origin hp (by omega) (by omega)]
      simp only [ffr_origin, fU_origin, fV_origin]
      unfold laO at hf
      by_cases hw : w < h
      · simp only [hw, decide_true, ↓reduceIte] at hf ⊢
        have t1 : ¬ (e1.swap.1 + 1 = h ∧ e1.swap.2 ≤ 1 ∧ e2.swap.2 + 1 = w ∧ e2.swap.1 ≤ 1) := by
          rcases m1 with e | e <;> rw [e] <;> simp only [Prod.swap_prod_mk] <;> omega
        have t2 : e2.swap.1 + 1 = h ∧ e2.swap.2 ≤ 1 ∧ e1.swap.2 + 1 = w ∧ e1.swap.1 ≤ 1 := by
          rcases m1 with e | e <;> rcases m2 with e' | e' <;> rw [e, e'] <;> simp only [Prod.swap_prod_mk] <;>
            omega
        simp only [t1, t2, and_self, ↓reduceIte]
        refine map_isSome (zCan_complete (n := n) (fun B' p y hi hs => ihS B' p y hi (by omega))
          (fun w' h' p y e1' e2' hi hs => ihZ w' h' p y e1' e2' hi (by omega)) g.swap (by omega) ?_ ?_ ?_)
        · rw [col_swap, h2, pT_swap, ← h2]
        · rw [col_swap, h1, pR_swap, ← h1]
        · have := LA.fits_unflip hf
          simpa only [col_swap] using this
      · simp only [hw, decide_false, Bool.false_eq_true, ↓reduceIte] at hf ⊢
        have t1 : e1.1 + 1 = w ∧ e1.2 ≤ 1 ∧ e2.2 + 1 = h ∧ e2.1 ≤ 1 := by
          rcases m1 with e | e <;> rcases m2 with e' | e' <;> rw [e, e'] <;> omega
        simp only [t1, and_self, ↓reduceIte]
        exact map_isSome (zCan_complete (n := n) (fun B' p y hi hs => ihS B' p y hi (by omega))
          (fun w' h' p y e1' e2' hi hs => ihZ w' h' p y e1' e2' hi (by omega)) g (by omega) h1 h2 hf)

/-- Completeness: `onePath` returns a path for every job satisfying `InvS`. -/
theorem onePath_complete {B : Box} {pi x : Cell} (h : InvS B pi x) : (onePath B pi x).isSome :=
  (gen1_complete _).1 _ _ _ h le_rfl

/-- One interior end: for a box with both sides at least 4 and aspect at
most 3, `π` within distance 1 of a corner and any other cell `x` of
compatible colour, `onePath` returns a Hamiltonian path of the box from `π`
to `x`. -/
theorem onePath_spec {B : Box} {pi x : Cell} (h : InvS B pi x) :
    ∃ P, onePath B pi x = some P ∧ Cover B [(pi, x)] [P] := by
  obtain ⟨P, hP⟩ := Option.isSome_iff_exists.1 (onePath_complete h)
  exact ⟨P, hP, onePath_sound hP⟩

end StGilbert
