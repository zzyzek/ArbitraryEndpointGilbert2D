/-
SPDX-License-Identifier: CC0-1.0
Dedicated to the public domain under CC0 1.0 Universal.
-/
import StGilbert.LongComplete

/-!
# Long boxes: completeness of rings and long one-interior jobs

`ringO_some`: a ring over a two-path box succeeds when the box's W job
satisfies its invariant and, for every admissible pair of ports, some top
cell of the strip gives corner jobs satisfying `InvLC` on the strip and on
the part above the box.
-/

namespace StGilbert.Long

open StGilbert.Two

/-- Admissibility does not change under a vertical shift. -/
theorem adm_shift {s t pa pb : Cell} {y0 : ℕ} (h1 : y0 ≤ s.2) (h2 : y0 ≤ t.2) (h3 : y0 ≤ pa.2)
    (h4 : y0 ≤ pb.2) (h : Adm (s.1, s.2 - y0) (t.1, t.2 - y0) (pa.1, pa.2 - y0) (pb.1, pb.2 - y0)) :
    Adm s t pa pb := by
  obtain ⟨hA, hB⟩ := h
  obtain ⟨s1, s2⟩ := s
  obtain ⟨t1, t2⟩ := t
  obtain ⟨a1, a2⟩ := pa
  obtain ⟨b1, b2⟩ := pb
  unfold Adm
  simp only [col] at hA hB h1 h2 h3 h4 ⊢
  refine ⟨fun e => ?_, fun e => ?_⟩
  · have := hA (by omega); omega
  · have := hB (by omega); omega

theorem ringO_some {n W ws y0 H V : ℕ} {s t : Cell}
    (hlc : ∀ B a b, B.w + B.h ≤ W + ws + V → InvLC B a b → (lcGo n B a b).isSome)
    (hW : 4 ≤ W) (hws : 4 ≤ ws) (hH : 4 ≤ H) (hV : y0 + H + 4 ≤ V)
    (hsh : ShapeOK ⟨0, y0, W, H⟩) (hev : evenB ⟨0, y0, W, H⟩)
    (hs : (⟨0, y0, W, H⟩ : Box).mem s) (ht : (⟨0, y0, W, H⟩ : Box).mem t)
    (hw : InvW false W H (s.1, s.2 - y0) (t.1, t.2 - y0))
    (hcol : ∀ pa pb : Cell, pa ∈ [(W - 1, y0), (W - 1, y0 + 1)] →
      pb ∈ [(0, y0 + H - 1), (1, y0 + H - 1)] → Adm s t pa pb →
      ∃ ry ∈ [V - 1, V - 2], InvLC ⟨W, y0, ws, V - y0⟩ (W, pa.2) (W, ry) ∧
        InvLC ⟨0, y0 + H, W, V - y0 - H⟩ (W - 1, ry) (pb.1, y0 + H)) :
    (ringO n W ws y0 H V s t).isSome := by
  unfold ringO
  dsimp only
  have hg : 4 ≤ W ∧ 4 ≤ ws ∧ 4 ≤ H ∧ y0 + H + 4 ≤ V ∧ ShapeOK ⟨0, y0, W, H⟩ ∧ evenB ⟨0, y0, W, H⟩ :=
    ⟨hW, hws, hH, hV, hsh, hev⟩
  simp only [hg, not_true_eq_false, ↓reduceIte, and_self]
  obtain ⟨pa', pb', hpa', hpb', hz⟩ := wGo_complete (W + H + 1) false W H _ _ (by omega) hw
  obtain ⟨z, hz'⟩ := Option.isSome_iff_exists.1 hz
  have hev' : W * H % 2 = 0 := hev
  have hadm' := wCover_adm hW hH hev' (wGo_sound _ _ _ _ _ _ _ _ _ hz')
  simp only [Box.mem] at hs ht
  have hpa2 : pa' = (W - 1, 0) ∨ pa' = (W - 1, 1) := hpa'
  have hpb2 : pb' = (0, H - 1) ∨ pb' = (1, H - 1) := by
    unfold IsPB wB1 at hpb'; simpa using hpb'
  set pa : Cell := (pa'.1, pa'.2 + y0) with hpa
  set pb : Cell := (pb'.1, pb'.2 + y0) with hpb
  have mpa : pa ∈ [(W - 1, y0), (W - 1, y0 + 1)] := by
    rcases hpa2 with rfl | rfl <;> simp [hpa, Nat.add_comm]
  have mpb : pb ∈ [(0, y0 + H - 1), (1, y0 + H - 1)] := by
    rcases hpb2 with rfl | rfl <;> simp [hpb] <;> omega
  have hadm : Adm s t pa pb := by
    refine adm_shift (y0 := y0) (by omega) (by omega) (by simp [hpa]) (by simp [hpb]) ?_
    have e1 : (pa.1, pa.2 - y0) = pa' := by simp [hpa]
    have e2 : (pb.1, pb.2 - y0) = pb' := by simp [hpb]
    rw [e1, e2]; exact hadm'
  obtain ⟨ry, hry, h1, h2⟩ := hcol pa pb mpa mpb hadm
  rw [List.findSome?_isSome_iff]
  refine ⟨pa, mpa, ?_⟩
  rw [List.findSome?_isSome_iff]
  refine ⟨pb, mpb, ?_⟩
  have hwat : (wAt (W + H + 1) ⟨0, y0, W, H⟩ (false, false) false false s t pa pb).isSome := by
    unfold wAt
    have hm : (⟨0, y0, W, H⟩ : Box).mem s ∧ (⟨0, y0, W, H⟩ : Box).mem t ∧
        (⟨0, y0, W, H⟩ : Box).mem pa ∧ (⟨0, y0, W, H⟩ : Box).mem pb := by
      simp only [Box.mem, hpa, hpb]
      rcases hpa2 with rfl | rfl <;> rcases hpb2 with rfl | rfl <;> simp <;> omega
    simp only [hm, not_true_eq_false, and_self, ↓reduceIte]
    have e : wGo (W + H + 1) false (fU ⟨0, y0, W, H⟩ false) (fV ⟨0, y0, W, H⟩ false)
        (ffr ⟨0, y0, W, H⟩ (false, false) false s) (ffr ⟨0, y0, W, H⟩ (false, false) false t)
        (ffr ⟨0, y0, W, H⟩ (false, false) false pa) (ffr ⟨0, y0, W, H⟩ (false, false) false pb) =
        wGo (W + H + 1) false W H (s.1, s.2 - y0) (t.1, t.2 - y0) pa' pb' := by
      simp [fU, fV, ffr, hpa, hpb]
    rw [e, hz']
    rfl
  refine bind_isSome hwat (fun z _ => ?_)
  rw [List.findSome?_isSome_iff]
  exact ⟨ry, hry, bind_isSome (hlc _ _ _ (by dsimp only; omega) h1)
    (fun _ _ => map_isSome (hlc _ _ _ (by dsimp only; omega) h2))⟩

/-- The port-colour condition of `ringO_some` from parities: an even strip,
and the part above the box even when the ends' colours differ, odd with the
ends' colour at its corners when they agree. -/
theorem ringO_cols {W ws y0 H V : ℕ} {s t : Cell} (hW : 4 ≤ W) (hws : 4 ≤ ws) (hH : 4 ≤ H)
    (hV : y0 + H + 4 ≤ V) (hwse : ws % 2 = 0)
    (hpar : (col s ≠ col t ∧ (W * (V - y0 - H)) % 2 = 0) ∨
      (col s = col t ∧ (W * (V - y0 - H)) % 2 = 1 ∧ (y0 + H) % 2 = col s)) :
    ∀ pa pb : Cell, pa ∈ [(W - 1, y0), (W - 1, y0 + 1)] →
      pb ∈ [(0, y0 + H - 1), (1, y0 + H - 1)] → Adm s t pa pb →
      ∃ ry ∈ [V - 1, V - 2], InvLC ⟨W, y0, ws, V - y0⟩ (W, pa.2) (W, ry) ∧
        InvLC ⟨0, y0 + H, W, V - y0 - H⟩ (W - 1, ry) (pb.1, y0 + H) := by
  intro pa pb hpa hpb hadm
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpa hpb
  obtain ⟨hA1, hA2⟩ := hadm
  -- the strip's top cell has the colour of pa
  have hry : ∃ ry ∈ [V - 1, V - 2], col (W, ry) = col pa := by
    by_cases h : col (W, V - 1) = col pa
    · exact ⟨V - 1, by simp, h⟩
    · refine ⟨V - 2, by simp, ?_⟩
      have := col_lt pa
      simp only [col] at h ⊢; omega
  obtain ⟨ry, hrym, hryc⟩ := hry
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hrym
  refine ⟨ry, by simp only [List.mem_cons, List.mem_nil_iff, or_false]; exact hrym, ?_, ?_⟩
  · -- the strip
    refine ⟨hws, by dsimp only; omega, ⟨fun h => ?_, fun _ => ?_⟩, (false, false), (false, true),
      by simp, ?_, ?_, ?_⟩
    · exfalso; simp only at h; omega
    · rcases hpa with rfl | rfl <;> simp only [col] at hryc ⊢ <;> omega
    · rcases hpa with rfl | rfl <;> exact ⟨by dsimp only [Box.mem]; omega, by dsimp only [cond]; omega⟩
    · exact ⟨by dsimp only [Box.mem]; omega, by dsimp only [cond]; omega⟩
    · by_cases h3 : ws < V - y0
      · exact Or.inr (Or.inr (Or.inl ⟨by dsimp only; omega, by simp⟩))
      · exact Or.inr (Or.inl (by dsimp only; omega))
  · -- the part above the box
    have hcp : col pa = col pb ∨ col pa ≠ col pb := by tauto
    refine ⟨hW, by dsimp only; omega, ⟨fun h => ?_, fun h => ?_⟩, (true, true), (false, false),
      by simp, ?_, ?_, ?_⟩
    · simp only at h
      rcases hpar with ⟨hd, he⟩ | ⟨hd, ho, hc⟩
      · exfalso; rw [Nat.mul_mod, h.1, h.2] at he; simp at he
      · have h1 := hA1 hd
        rcases hpa with rfl | rfl <;> rcases hpb with rfl | rfl <;>
          simp only [col, and_true] at * <;> omega
    · simp only at h
      rcases hpar with ⟨hd, he⟩ | ⟨hd, ho, hc⟩
      · have h2 := hA2 hd
        rcases hpa with rfl | rfl <;> rcases hpb with rfl | rfl <;>
          simp only [col] at * <;> omega
      · exfalso; apply h
        constructor <;> by_contra hc' <;> simp only [Nat.mod_two_ne_one] at hc' <;>
          rw [Nat.mul_mod] at ho <;> simp [hc'] at ho
    · exact ⟨by dsimp only [Box.mem]; omega, by dsimp only [cond]; omega⟩
    · rcases hpb with rfl | rfl <;> exact ⟨by dsimp only [Box.mem]; omega, by dsimp only [cond]; omega⟩
    · by_cases h3 : W < V - y0 - H
      · exact Or.inr (Or.inr (Or.inl ⟨by dsimp only; omega, by simp⟩))
      · by_cases h4 : V - y0 - H < W
        · exact Or.inr (Or.inr (Or.inr ⟨by dsimp only; omega, by simp⟩))
        · exact Or.inl ⟨hW, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩

/-! ## Long one-interior jobs: the top step -/

/-- Height of the top part: `3U`, or `3U - 1` when `U` is odd and `V` even,
or `V - 4` when that leaves fewer than 4 rows below. -/
def topH (U V : ℕ) : ℕ :=
  let h0 := if U % 2 = 1 ∧ V % 2 = 0 then 3 * U - 1 else 3 * U
  if V < h0 + abL U then (if U % 2 = 1 ∧ abL U % 2 = 1 then V - abL U - 1 else V - abL U)
  else h0

theorem abL_facts (U : ℕ) : 8 ≤ abL U ∧ (U + 2) / 3 ≤ abL U ∧ abL U ≤ U / 3 + 8 := by
  unfold abL; omega

theorem topH_facts {U V : ℕ} (hU : 4 ≤ U) (hUV : 3 * U < V) :
    abL U ≤ V - topH U V ∧ topH U V + 4 ≤ V ∧ topH U V ≤ 3 * U ∧ 3 * U - abL U ≤ topH U V ∧
    topH U V ∈ [3 * U, 3 * U - 1, V - abL U, V - abL U - 1] ∧
    (U % 2 = 1 → (V - topH U V) % 2 = 0) ∧
    (U % 2 = 1 → V % 2 = 0 → topH U V % 2 = 0) ∧
    (3 * U - 1 ≤ topH U V ∨ V - topH U V ≤ abL U + 1) := by
  unfold topH abL
  dsimp only
  split_ifs with h1 h2 h3 h3 h2 <;> simp <;> omega

set_option maxHeartbeats 1000000 in
theorem lsTop_some {lc : Box → Cell → Cell → Option (List Cell)} {U V : ℕ} {p x : Cell}
    (hlc : ∀ B a b, B.w + B.h ≤ U + V → InvLC B a b → (lc B a b).isSome) (hU : 4 ≤ U) (hUV : 3 * U < V) (hp : p.1 + p.2 ≤ 1)
    (hx : (boxO U V).mem x) (hc : Compat (boxO U V) p x)
    (hxt : V - topH U V ≤ x.2) (hxj : ¬ (x = (U - 1, V - topH U V) ∧ (U * V) % 2 = 1)) :
    ([3 * U, 3 * U - 1, V - abL U, V - abL U - 1].findSome? fun ht =>
      if abL U ≤ V - ht ∧ ht + 4 ≤ V ∧ V - ht ≤ x.2 ∧ ht ≤ 3 * U then
        (lc ⟨0, 0, U, V - ht⟩ p (pickC (U - 1, V - ht - 1) (U - 2, V - ht - 1)
            (needC ⟨0, 0, U, V - ht⟩ p))).bind fun P1 =>
          (onePath ⟨0, V - ht, U, ht⟩ ((pickC (U - 1, V - ht - 1) (U - 2, V - ht - 1)
            (needC ⟨0, 0, U, V - ht⟩ p)).1, V - ht) x).map fun P2 => P1 ++ P2
      else none).isSome := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, -⟩ := topH_facts hU hUV
  rw [List.findSome?_isSome_iff]
  refine ⟨topH U V, f5, ?_⟩
  generalize topH U V = ht at f1 f2 f3 f4 f6 f7 hxt hxj
  have f4' : 3 * U - max 8 ((U + 2) / 3) ≤ ht := f4
  clear f4
  simp only [f1, f2, hxt, f3, and_self, ↓reduceIte]
  generalize hm : V - ht = m at f1 f6 hxt hxj
  have hLe : evenB (⟨0, 0, U, m⟩ : Box) := by
    unfold evenB; simp only
    rcases Nat.even_or_odd U with ⟨r, hr⟩ | ⟨r, hr⟩
    · subst hr; rw [show (r + r) * m = 2 * (r * m) by ring]; omega
    · have := f6 (by omega); obtain ⟨q, hq⟩ : ∃ q, m = 2 * q := ⟨m / 2, by omega⟩
      subst hq; rw [show U * (2 * q) = 2 * (U * q) by ring]; omega
  generalize hj : pickC (U - 1, m - 1) (U - 2, m - 1) (needC ⟨0, 0, U, m⟩ p) = j
  have hjc : col j = 1 - col p := by
    rw [← hj]; unfold needC; simp only [hLe, ↓reduceIte]
    exact col_pickC (by simp only [col]; omega) (by have := col_lt p; omega)
  have hj2 : j.2 = m - 1 := by rw [← hj]; exact pickC_snd _ _ _ _
  have hj1 : j.1 = U - 1 ∨ j.1 = U - 2 := by rw [← hj]; unfold pickC; split_ifs <;> simp
  obtain ⟨c1, c2⟩ := hc
  obtain ⟨p1, p2⟩ := p
  obtain ⟨x1, x2⟩ := x
  obtain ⟨j1, j2⟩ := j
  simp only [boxO, Box.mem] at hx c1 c2
  simp only [col] at hjc hj2 hj1 hp c1 c2 hxt hxj ⊢
  refine bind_isSome (hlc _ _ _ (by dsimp only; omega) ?_) (fun P1 _ => map_isSome (onePath_complete ?_))
  · -- the corner job below
    have hodd : ¬ (U % 2 = 1 ∧ m % 2 = 1) := by
      intro h; unfold evenB at hLe; simp only at hLe; rw [Nat.mul_mod, h.1, h.2] at hLe; simp at hLe
    refine ⟨hU, by dsimp only; omega, ⟨fun h => absurd h hodd, fun _ => by simp only [col]; omega⟩,
      (false, false), (true, true), by simp, ⟨by dsimp only [Box.mem]; omega, by dsimp only [cond]; omega⟩,
      ⟨by dsimp only [Box.mem]; omega, by dsimp only [cond]; omega⟩, ?_⟩
    by_cases h3 : 3 * U < m
    · exact Or.inr (Or.inr (Or.inl ⟨by dsimp only; omega, by simp⟩))
    · by_cases h4 : 3 * m < U
      · exact Or.inr (Or.inr (Or.inr ⟨by dsimp only; omega, by simp⟩))
      · exact Or.inl ⟨hU, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩
  · -- the top part
    refine ⟨⟨hU, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩,
      by dsimp only [Box.mem]; omega, ?_, ⟨fun h => ?_, fun h => ?_⟩, (true, false),
      ⟨by dsimp only [Box.mem]; omega, by dsimp only [cond]; omega⟩⟩
    · intro he
      simp only [Prod.mk.injEq] at he
      apply hxj
      refine ⟨by simp only [Prod.mk.injEq]; omega, ?_⟩
      by_contra hev
      have := c2 (by intro h; apply hev; rw [Nat.mul_mod, h.1, h.2])
      omega
    · simp only at h
      have hb := c1 ⟨h.1, by omega⟩
      simp only [col] at hb ⊢; omega
    · simp only at h
      have hb : ¬ (U % 2 = 1 ∧ V % 2 = 1) := fun h' => h ⟨h'.1, by omega⟩
      have := c2 hb
      simp only [col] at this ⊢; omega

/-! ## Long one-interior jobs: the ring with `p` in the two-path box -/

/-- The even one of `a`, `a + 1`. -/
def evenOf (a : ℕ) : ℕ := if a % 2 = 0 then a else a + 1

theorem evenOf_facts (a : ℕ) : evenOf a % 2 = 0 ∧ a ≤ evenOf a ∧ evenOf a ≤ a + 1 := by
  unfold evenOf; split_ifs <;> omega

/-- Strip width of the ring with `p` in the box: about half the width, or
about a quarter when `x` is close to the strip. -/
def ws0R (U x1 : ℕ) : ℕ := if x1 + evenOf (U / 2) + 1 < U then evenOf (U / 2) else evenOf (max 4 (U / 4))

theorem ws0R_mem (U x1 : ℕ) : ws0R U x1 ∈ wsL U := by
  unfold ws0R evenOf wsL; split_ifs <;> simp

/-- The W invariant of a two-path box `W × H` at the origin whose ends are
`p` next to `(0,0)` and `x` away from the port cells, with compatible colours. -/
theorem invW_ring0 {W H p1 p2 x1 x2 : ℕ} (hW : 9 ≤ W) (hH : 9 ≤ H) (hWH : W ≤ 3 * H) (hHW : H ≤ 3 * W)
    (hev : (W * H) % 2 = 0) (hp : p1 + p2 ≤ 1) (hx1 : x1 + 2 ≤ W) (hx2 : x2 + 2 ≤ H)
    (hpx : ¬ (p1 = x1 ∧ p2 = x2))
    (hcol : (p1 + p2) % 2 ≠ (x1 + x2) % 2 ∨ ((p1 + p2) % 2 = 0 ∧ (x1 + x2) % 2 = 0)) :
    InvW false W H (p1, p2) (x1, x2) := by
  refine ⟨⟨by dsimp only [boxO]; omega, by dsimp only [boxO]; omega, by dsimp only [boxO]; omega,
    by dsimp only [boxO]; omega⟩, hev, ⟨by dsimp only [boxO]; omega, by dsimp only [boxO]; omega,
    by dsimp only [boxO]; omega, by dsimp only [boxO]; omega⟩,
    ⟨by dsimp only [boxO]; omega, by dsimp only [boxO]; omega, by dsimp only [boxO]; omega,
    by dsimp only [boxO]; omega⟩, by simp only [ne_eq, Prod.mk.injEq]; exact hpx,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | (simp only [ne_eq, Prod.mk.injEq, wB1, Bool.false_eq_true, ↓reduceIte]; omega)
    | skip
  · unfold wTrap trapAt Adj; omega
  · unfold wInf; intro h; exact absurd h.2.1 (by omega)

/-- The parameters of the ring with `p` in the box: strip width `ws`, box
height `H0 + dh`. -/
theorem ring0_nums {U V x1 x2 ws H0 dh : ℕ} (hU : 20 ≤ U) (hUV : 3 * U < V)
    (hx1 : x1 < U / 2) (hx2 : x2 < max 8 ((U + 2) / 3) + 3)
    (hws : (ws % 2 = 0 ∧ U / 2 ≤ ws ∧ ws ≤ U / 2 + 1 ∧ x1 + ws + 1 < U) ∨
      (ws % 2 = 0 ∧ max 4 (U / 4) ≤ ws ∧ ws ≤ max 4 (U / 4) + 1 ∧ U ≤ x1 + U / 2 + 2))
    (hH0 : H0 = max (x2 + 1) (U - ws))
    (hdh : (U % 2 = 1 → (H0 + dh) % 2 = 0) ∧ (U % 2 = 0 → x2 + 2 ≤ H0 + dh) ∧ dh ≤ 1) :
    9 ≤ U - ws ∧ 9 ≤ H0 + dh ∧ U - ws ≤ 3 * (H0 + dh) ∧ H0 + dh ≤ 3 * (U - ws) ∧
    H0 + dh + abL U ≤ V ∧ x1 + 2 ≤ U - ws ∧ x2 + 2 ≤ H0 + dh ∧ 4 ≤ ws := by
  unfold abL
  omega

set_option maxHeartbeats 1000000 in
theorem ring0_some {k U V : ℕ} {p x : Cell} (hk : U + V ≤ k) (hU : 20 ≤ U) (hUV : 3 * U < V)
    (hp : p.1 + p.2 ≤ 1) (hx : (boxO U V).mem x) (hpx : p ≠ x) (hc : Compat (boxO U V) p x)
    (hx1 : x.1 < U / 2) (hx2 : x.2 < max 8 ((U + 2) / 3) + 3) :
    ((wsL U).findSome? fun ws => [0, 1].findSome? fun dh =>
      if x.1 + ws < U ∧ max (x.2 + 1) (U - ws) + dh ≤ 3 * (U - ws) ∧
          max (x.2 + 1) (U - ws) + dh + abL U ≤ V then
        ringO (k + 1) (U - ws) ws 0 (max (x.2 + 1) (U - ws) + dh) V p x else none).isSome := by
  obtain ⟨hpm, hpd⟩ := hc
  obtain ⟨p1, p2⟩ := p
  obtain ⟨x1, x2⟩ := x
  simp only [boxO, Box.mem] at hx hpm hpd
  simp only [col] at hpm hpd
  simp only [ne_eq, Prod.mk.injEq] at hpx hp hx1 hx2 ⊢
  -- colours of the ends
  have hcol : (p1 + p2) % 2 ≠ (x1 + x2) % 2 ∨ ((p1 + p2) % 2 = 0 ∧ (x1 + x2) % 2 = 0) := by
    by_cases h : U % 2 = 1 ∧ V % 2 = 1
    · right; have := hpm h; omega
    · left; exact hpd h
  have hodd : U % 2 = 1 → V % 2 = 1 → (p1 + p2) % 2 = 0 ∧ (x1 + x2) % 2 = 0 := fun h1 h2 => by
    have := hpm ⟨h1, h2⟩; omega
  have heven : ¬ (U % 2 = 1 ∧ V % 2 = 1) → (p1 + p2) % 2 ≠ (x1 + x2) % 2 := hpd
  clear hpm hpd
  -- the strip width
  rw [List.findSome?_isSome_iff]
  refine ⟨ws0R U x1, ws0R_mem U x1, ?_⟩
  have hws : (ws0R U x1 % 2 = 0 ∧ U / 2 ≤ ws0R U x1 ∧ ws0R U x1 ≤ U / 2 + 1 ∧ x1 + ws0R U x1 + 1 < U) ∨
      (ws0R U x1 % 2 = 0 ∧ max 4 (U / 4) ≤ ws0R U x1 ∧ ws0R U x1 ≤ max 4 (U / 4) + 1 ∧
        U ≤ x1 + U / 2 + 2) := by
    have e1 := evenOf_facts (U / 2)
    have e2 := evenOf_facts (max 4 (U / 4))
    unfold ws0R; split_ifs with h
    · left; omega
    · right; omega
  generalize ws0R U x1 = ws at hws
  -- the box height
  generalize hH0 : max (x2 + 1) (U - ws) = H0
  have hdh : ∃ dh, dh ∈ [0, 1] ∧ (U % 2 = 1 → (H0 + dh) % 2 = 0) ∧ (U % 2 = 0 → x2 + 2 ≤ H0 + dh) ∧
      dh ≤ 1 := by
    by_cases hU2 : U % 2 = 1
    · by_cases hH : H0 % 2 = 0
      · exact ⟨0, by simp, fun _ => by omega, fun h => by omega, by omega⟩
      · exact ⟨1, by simp, fun _ => by omega, fun h => by omega, by omega⟩
    · by_cases hx : x2 + 2 ≤ H0
      · exact ⟨0, by simp, fun h => by omega, fun _ => by omega, by omega⟩
      · exact ⟨1, by simp, fun h => by omega, fun _ => by omega, by omega⟩
  obtain ⟨dh, hdm, hdh1, hdh2, hdh3⟩ := hdh
  have nums := ring0_nums hU hUV hx1 hx2 hws hH0.symm ⟨hdh1, hdh2, hdh3⟩
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8⟩ := nums
  have hwse : ws % 2 = 0 := by rcases hws with h | h <;> exact h.1
  rw [List.findSome?_isSome_iff]
  refine ⟨dh, hdm, ?_⟩
  have hc1 : x1 + ws < U ∧ H0 + dh ≤ 3 * (U - ws) ∧ H0 + dh + abL U ≤ V := ⟨by omega, n4, n5⟩
  simp only [hc1, and_self, ↓reduceIte]
  have hevM : (U - ws) * (H0 + dh) % 2 = 0 := by
    rcases Nat.even_or_odd U with ⟨r, hr⟩ | ⟨r, hr⟩
    · have : (U - ws) % 2 = 0 := by omega
      rw [Nat.mul_mod, this]; simp
    · have : (H0 + dh) % 2 = 0 := hdh1 (by omega)
      rw [Nat.mul_mod, this]; simp
  refine ringO_some (fun B a b hb hi => lcGo_complete _ _ _ _ (by omega) hi) (by omega) n8
    (by omega) (by omega) ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega,
      by dsimp only; omega⟩ hevM (by dsimp only [Box.mem]; omega) (by dsimp only [Box.mem]; omega)
    ?_ (ringO_cols (by omega) n8 (by omega) (by omega) hwse ?_)
  · simp only [Nat.sub_zero]
    exact invW_ring0 n1 n2 n3 n4 hevM hp n6 n7 hpx hcol
  · -- parities of the part above the box
    simp only [col]
    rcases Nat.even_or_odd U with ⟨r, hr⟩ | ⟨r, hr⟩
    · left
      refine ⟨heven (by omega), ?_⟩
      have : (U - ws) % 2 = 0 := by omega
      rw [Nat.mul_mod, this]; simp
    · have hH : (H0 + dh) % 2 = 0 := hdh1 (by omega)
      by_cases hV : V % 2 = 0
      · left
        refine ⟨heven (by omega), ?_⟩
        have h1 : (V - 0 - (H0 + dh)) % 2 = 0 := by omega
        rw [Nat.mul_mod, h1]; simp
      · right
        have hd := hodd (by omega) (by omega)
        refine ⟨by omega, ?_, by omega⟩
        have h1 : (U - ws) % 2 = 1 := by omega
        have h2 : (V - 0 - (H0 + dh)) % 2 = 1 := by omega
        rw [Nat.mul_mod, h1, h2]

/-! ## Long one-interior jobs: the ring with a corner job below -/

/-- The W invariant of a two-path box `W × H` at the origin with ends `(ex, 0)`
on its bottom row next to the bottom-left corner and `(x1, x2)` at least two
rows from its bottom and top. -/
theorem invW_ringB {W H ex x1 x2 : ℕ} (hW : 9 ≤ W) (hH : 9 ≤ H) (hWH : W ≤ 3 * H) (hHW : H ≤ 3 * W)
    (hev : (W * H) % 2 = 0) (hex : ex ≤ 1) (hx1 : x1 < W) (hx2 : 2 ≤ x2) (hx3 : x2 + 2 ≤ H) :
    InvW false W H (ex, 0) (x1, x2) := by
  refine ⟨⟨by dsimp only [boxO]; omega, by dsimp only [boxO]; omega, by dsimp only [boxO]; omega,
    by dsimp only [boxO]; omega⟩, hev, ⟨by dsimp only [boxO]; omega, by dsimp only [boxO]; omega,
    by dsimp only [boxO]; omega, by dsimp only [boxO]; omega⟩,
    ⟨by dsimp only [boxO]; omega, by dsimp only [boxO]; omega, by dsimp only [boxO]; omega,
    by dsimp only [boxO]; omega⟩, by simp only [ne_eq, Prod.mk.injEq]; omega,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | (simp only [ne_eq, Prod.mk.injEq, wB1, Bool.false_eq_true, ↓reduceIte]; omega)
    | skip
  · unfold wTrap trapAt Adj; omega
  · unfold wInf; intro h; exact absurd h.2.1 (by omega)

/-- Strip width of the ring with a corner job below. -/
def wsBR (U x1 : ℕ) : ℕ := if x1 + evenOf (U / 2) < U then evenOf (U / 2) else evenOf (max 4 (U / 4))

theorem wsBR_mem (U x1 : ℕ) : wsBR U x1 ∈ wsL U := by
  unfold wsBR evenOf wsL; split_ifs <;> simp

/-- The parameters of the ring with a corner job below. -/
theorem ringB_nums {U V x1 x2 ws dh a0 da : ℕ} (hU : 20 ≤ U) (hUV : 3 * U < V)
    (hx1 : x1 ≤ (U - 1) / 2) (hx2 : max 8 ((U + 2) / 3) + 3 ≤ x2) (hx3 : x2 + 3 * U ≤ V + 4)
    (hws : (ws % 2 = 0 ∧ U / 2 ≤ ws ∧ ws ≤ U / 2 + 1 ∧ x1 + ws < U) ∨
      (ws % 2 = 0 ∧ max 4 (U / 4) ≤ ws ∧ ws ≤ max 4 (U / 4) + 1 ∧ U ≤ x1 + U / 2 + 1))
    (hdh : dh ≤ 1) (hda : da ≤ 1)
    (ha0 : a0 = clampN (x2 - (U - ws + dh) / 2) (max 8 ((U + 2) / 3)) (V - 4 - (U - ws + dh))) :
    9 ≤ U - ws ∧ 9 ≤ U - ws + dh ∧ U - ws ≤ 3 * (U - ws + dh) ∧ U - ws + dh ≤ 3 * (U - ws) ∧
    8 ≤ a0 + da ∧ a0 + da + (U - ws + dh) + abL U ≤ V ∧ a0 + da + 2 ≤ x2 ∧
    x2 + 2 ≤ a0 + da + (U - ws + dh) ∧ x1 < U - ws ∧ 4 ≤ ws := by
  unfold clampN at ha0
  unfold abL
  omega

/-- The corner job below the box: from `p` next to a bottom corner to the
entry cell `(ex, a - 1)` of the colour other than `p`'s. -/
theorem ringB_bot {k U a p1 p2 ex : ℕ} (hk : U + a < k + 1) (hU : 20 ≤ U) (ha : 8 ≤ a)
    (hp : p2 ≤ 1 ∧ (p1 + p2 ≤ 1 ∨ U ≤ p1 + 2 - p2)) (hpU : p1 < U) (hBe : (U * a) % 2 = 0)
    (hex : ex ≤ 1) (hexc : (ex + (a - 1)) % 2 = 1 - (p1 + p2) % 2) :
    (lcGo (k + 1) ⟨0, 0, U, a⟩ (p1, p2) (ex, a - 1)).isSome := by
  refine lcGo_complete _ _ _ _ (by dsimp only; omega) ?_
  refine ⟨by dsimp only; omega, by dsimp only; omega, ⟨fun h => ?_, fun _ => by simp only [col]; omega⟩,
    (decide (1 < p1), false), (false, true), by simp, ?_, ?_, Or.inr (Or.inl (by dsimp only; omega))⟩
  · exfalso; simp only at h; rw [Nat.mul_mod, h.1, h.2] at hBe; simp at hBe
  · refine ⟨by dsimp only [Box.mem]; omega, ?_⟩
    by_cases h1 : 1 < p1
    · simp only [h1, decide_true, cond]; omega
    · simp only [h1, decide_false, cond]; omega
  · exact ⟨by dsimp only [Box.mem]; omega, by dsimp only [cond]; omega⟩

/-- Parities for the ring with a corner job below. -/
theorem ringB_par {U V ws dh a ex p1 p2 x1 x2 : ℕ} (ha1 : 1 ≤ a) (hwse : ws % 2 = 0)
    (hwsU : ws ≤ U) (hHV : a + (U - ws + dh) ≤ V)
    (hdh1 : U % 2 = 1 → (U - ws + dh) % 2 = 0) (hda1 : U % 2 = 1 → a % 2 = 0)
    (hexc : (ex + (a - 1)) % 2 = 1 - (p1 + p2) % 2)
    (hodd : U % 2 = 1 → V % 2 = 1 → (p1 + p2) % 2 = 0 ∧ (x1 + x2) % 2 = 0)
    (heven : ¬ (U % 2 = 1 ∧ V % 2 = 1) → (p1 + p2) % 2 ≠ (x1 + x2) % 2) :
    (col (ex, a) ≠ col (x1, x2) ∧ ((U - ws) * (V - a - (U - ws + dh))) % 2 = 0) ∨
      (col (ex, a) = col (x1, x2) ∧ ((U - ws) * (V - a - (U - ws + dh))) % 2 = 1 ∧
        (a + (U - ws + dh)) % 2 = col (ex, a)) := by
  simp only [col]
  rcases Nat.even_or_odd U with ⟨r, hr⟩ | ⟨r, hr⟩
  · left
    refine ⟨by have := heven (by omega); omega, ?_⟩
    have : (U - ws) % 2 = 0 := by omega
    rw [Nat.mul_mod, this]; simp
  · have hH : (U - ws + dh) % 2 = 0 := hdh1 (by omega)
    have ha : a % 2 = 0 := hda1 (by omega)
    by_cases hV : V % 2 = 0
    · left
      refine ⟨by have := heven (by omega); omega, ?_⟩
      have h1 : (V - a - (U - ws + dh)) % 2 = 0 := by omega
      rw [Nat.mul_mod, h1]; simp
    · right
      have hd := hodd (by omega) (by omega)
      refine ⟨by omega, ?_, by omega⟩
      have h1 : (U - ws) % 2 = 1 := by omega
      have h2 : (V - a - (U - ws + dh)) % 2 = 1 := by omega
      rw [Nat.mul_mod, h1, h2]

/-- The ring over the box `[0, U - ws) × [a, a + H)` with ends `(ex, a)` and `x`. -/
theorem ringB_ring {k U V ws dh a ex x1 x2 : ℕ} (hk : U + V ≤ k)
    (n1 : 9 ≤ U - ws) (n2 : 9 ≤ U - ws + dh) (n3 : U - ws ≤ 3 * (U - ws + dh))
    (n4 : U - ws + dh ≤ 3 * (U - ws)) (n6 : a + (U - ws + dh) + 4 ≤ V) (n7 : a + 2 ≤ x2)
    (n8 : x2 + 2 ≤ a + (U - ws + dh)) (n9 : x1 < U - ws) (n10 : 4 ≤ ws) (hwse : ws % 2 = 0)
    (hex : ex ≤ 1) (hevM : (U - ws) * (U - ws + dh) % 2 = 0)
    (hpar : (col (ex, a) ≠ col (x1, x2) ∧ ((U - ws) * (V - a - (U - ws + dh))) % 2 = 0) ∨
      (col (ex, a) = col (x1, x2) ∧ ((U - ws) * (V - a - (U - ws + dh))) % 2 = 1 ∧
        (a + (U - ws + dh)) % 2 = col (ex, a))) :
    (ringO (k + 1) (U - ws) ws a (U - ws + dh) V (ex, a) (x1, x2)).isSome := by
  refine ringO_some (fun B a b hb hi => lcGo_complete _ _ _ _ (by omega) hi) (by omega) n10
    (by omega) n6 ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega,
      by dsimp only; omega⟩ hevM (by dsimp only [Box.mem]; omega) (by dsimp only [Box.mem]; omega)
    ?_ (ringO_cols (by omega) n10 (by omega) n6 hwse hpar)
  simp only [Nat.sub_self]
  exact invW_ringB n1 n2 n3 n4 hevM hex n9 (by omega) (by omega)

theorem ringB_some {k U V : ℕ} {p x : Cell} (hk : U + V ≤ k) (hU : 20 ≤ U) (hUV : 3 * U < V)
    (hp : p.2 ≤ 1 ∧ (p.1 + p.2 ≤ 1 ∨ U ≤ p.1 + 2 - p.2)) (hpU : p.1 < U)
    (hx : (boxO U V).mem x) (hc : Compat (boxO U V) p x)
    (hx1 : x.1 ≤ (U - 1) / 2) (hx2 : max 8 ((U + 2) / 3) + 3 ≤ x.2) (hx3 : x.2 + 3 * U ≤ V + 4) :
    ((wsL U).findSome? fun ws => [0, 1].findSome? fun dh => [0, 1].findSome? fun da =>
      if clampN (x.2 - (U - ws + dh) / 2) (max 8 ((U + 2) / 3)) (V - 4 - (U - ws + dh)) + da ≤ x.2 ∧
          x.2 < clampN (x.2 - (U - ws + dh) / 2) (max 8 ((U + 2) / 3)) (V - 4 - (U - ws + dh)) + da +
            (U - ws + dh) ∧
          clampN (x.2 - (U - ws + dh) / 2) (max 8 ((U + 2) / 3)) (V - 4 - (U - ws + dh)) + da +
            (U - ws + dh) + abL U ≤ V then
        [0, 1].findSome? fun ex =>
          (lcGo (k + 1) ⟨0, 0, U, clampN (x.2 - (U - ws + dh) / 2) (max 8 ((U + 2) / 3))
              (V - 4 - (U - ws + dh)) + da⟩ p
              (ex, clampN (x.2 - (U - ws + dh) / 2) (max 8 ((U + 2) / 3)) (V - 4 - (U - ws + dh)) +
                da - 1)).bind fun P0 =>
            (ringO (k + 1) (U - ws) ws (clampN (x.2 - (U - ws + dh) / 2) (max 8 ((U + 2) / 3))
                (V - 4 - (U - ws + dh)) + da) (U - ws + dh) V
                (ex, clampN (x.2 - (U - ws + dh) / 2) (max 8 ((U + 2) / 3)) (V - 4 - (U - ws + dh)) +
                  da) x).map fun P1 => P0 ++ P1
      else none).isSome := by
  obtain ⟨hpm, hpd⟩ := hc
  obtain ⟨p1, p2⟩ := p
  obtain ⟨x1, x2⟩ := x
  simp only [boxO, Box.mem] at hx hpm hpd
  simp only [col] at hpm hpd
  simp only at hp hpU hx1 hx2 hx3 ⊢
  have hodd : U % 2 = 1 → V % 2 = 1 → (p1 + p2) % 2 = 0 ∧ (x1 + x2) % 2 = 0 := fun h1 h2 => by
    have := hpm ⟨h1, h2⟩; omega
  have heven : ¬ (U % 2 = 1 ∧ V % 2 = 1) → (p1 + p2) % 2 ≠ (x1 + x2) % 2 := hpd
  clear hpm hpd
  rw [List.findSome?_isSome_iff]
  refine ⟨wsBR U x1, wsBR_mem U x1, ?_⟩
  have hws : (wsBR U x1 % 2 = 0 ∧ U / 2 ≤ wsBR U x1 ∧ wsBR U x1 ≤ U / 2 + 1 ∧ x1 + wsBR U x1 < U) ∨
      (wsBR U x1 % 2 = 0 ∧ max 4 (U / 4) ≤ wsBR U x1 ∧ wsBR U x1 ≤ max 4 (U / 4) + 1 ∧
        U ≤ x1 + U / 2 + 1) := by
    have e1 := evenOf_facts (U / 2)
    have e2 := evenOf_facts (max 4 (U / 4))
    unfold wsBR; split_ifs with h
    · left; omega
    · right; omega
  generalize wsBR U x1 = ws at hws
  have hwse : ws % 2 = 0 := by rcases hws with h | h <;> exact h.1
  have hdh : ∃ dh, dh ∈ [0, 1] ∧ (U % 2 = 1 → (U - ws + dh) % 2 = 0) ∧ dh ≤ 1 := by
    by_cases h : (U - ws) % 2 = 0
    · exact ⟨0, by simp, fun _ => by omega, by omega⟩
    · exact ⟨1, by simp, fun _ => by omega, by omega⟩
  obtain ⟨dh, hdm, hdh1, hdh2⟩ := hdh
  rw [List.findSome?_isSome_iff]
  refine ⟨dh, hdm, ?_⟩
  generalize ha0 : clampN (x2 - (U - ws + dh) / 2) (max 8 ((U + 2) / 3)) (V - 4 - (U - ws + dh)) = a0
  have hda : ∃ da, da ∈ [0, 1] ∧ (U % 2 = 1 → (a0 + da) % 2 = 0) ∧ da ≤ 1 := by
    by_cases h : a0 % 2 = 0
    · exact ⟨0, by simp, fun _ => by omega, by omega⟩
    · exact ⟨1, by simp, fun _ => by omega, by omega⟩
  obtain ⟨da, hdam, hda1, hda2⟩ := hda
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10⟩ :=
    ringB_nums hU hUV hx1 hx2 hx3 hws hdh2 hda2 ha0.symm
  rw [List.findSome?_isSome_iff]
  refine ⟨da, hdam, ?_⟩
  have hc1 : a0 + da ≤ x2 ∧ x2 < a0 + da + (U - ws + dh) ∧ a0 + da + (U - ws + dh) + abL U ≤ V :=
    ⟨by omega, by omega, n6⟩
  simp only [hc1, and_self, ↓reduceIte]
  generalize a0 + da = a at n5 n6 n7 n8 hda1 ⊢
  clear ha0 hc1 hdm hdam
  have hBe : (U * a) % 2 = 0 := by
    rcases Nat.even_or_odd U with ⟨r, hr⟩ | ⟨r, hr⟩
    · have : U % 2 = 0 := by omega
      rw [Nat.mul_mod, this]; simp
    · have : a % 2 = 0 := hda1 (by omega)
      rw [Nat.mul_mod, this]; simp
  have hex : ∃ ex, ex ∈ [0, 1] ∧ (ex + (a - 1)) % 2 = 1 - (p1 + p2) % 2 ∧ ex ≤ 1 := by
    by_cases h : (0 + (a - 1)) % 2 = 1 - (p1 + p2) % 2
    · exact ⟨0, by simp, h, by omega⟩
    · exact ⟨1, by simp, by omega, by omega⟩
  obtain ⟨ex, hexm, hexc, hex2⟩ := hex
  rw [List.findSome?_isSome_iff]
  refine ⟨ex, hexm, ?_⟩
  have hevM : (U - ws) * (U - ws + dh) % 2 = 0 := by
    rcases Nat.even_or_odd U with ⟨r, hr⟩ | ⟨r, hr⟩
    · have : (U - ws) % 2 = 0 := by omega
      rw [Nat.mul_mod, this]; simp
    · have : (U - ws + dh) % 2 = 0 := hdh1 (by omega)
      rw [Nat.mul_mod, this]; simp
  have hpar := ringB_par (by omega) hwse (by omega) (by omega) hdh1 hda1 hexc hodd heven
  exact bind_isSome (ringB_bot (by omega) hU n5 hp hpU hBe hex2 hexc)
    (fun _ _ => map_isSome (ringB_ring hk n1 n2 n3 n4 (by have := abL_facts U; omega) n7 n8 n9 n10 hwse hex2
      hevM hpar))

/-! ## Long one-interior jobs: the column split -/

/-- A long one-interior job on the right column `[c, c + w) × [0, V)` from a
cell next to its top-left corner to a cell `x` low enough for the top step
in the column's frame. -/
theorem lsGoR_some {k c w V py : ℕ} {x : Cell} (hk : c + w + V ≤ k) (hc1 : 1 ≤ c) (hw : 4 ≤ w)
    (hwV : 3 * w < V)
    (hpy : V ≤ py + 2) (hpyV : py < V) (hx : (⟨c, 0, w, V⟩ : Box).mem x) (hxt : x.2 + 2 ≤ topH w V)
    (hc : Compat ⟨c, 0, w, V⟩ (c, py) x) : (lsGo1 k ⟨c, 0, w, V⟩ (c, py) x).isSome := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have tf := topH_facts hw hwV
  simp only [lsGo1]
  have hns : ¬ ShapeOK (⟨c, 0, w, V⟩ : Box) := by unfold ShapeOK; dsimp only; omega
  simp only [hns, ↓reduceIte, hx, not_true_eq_false]
  have hnear : NearC (⟨c, 0, w, V⟩ : Box) (false, true) (c, py) :=
    ⟨by dsimp only [Box.mem]; omega, by dsimp only [cond]; omega⟩
  obtain ⟨k0, hk0, hk0'⟩ := nearK_complete ⟨_, hnear⟩
  have hkk : k0 = (false, true) := nearC_unique (by dsimp only; omega) (by dsimp only; omega) hk0' hnear
  subst hkk
  rw [hk0]
  simp only
  have hsw : lsw (⟨c, 0, w, V⟩ : Box) = false := by simp [lsw]; omega
  rw [hsw]
  have hpm : (⟨c, 0, w, V⟩ : Box).mem (c, py) := hnear.1
  have hcf := compat_ffr (false, true) false hpm hx hc
  refine map_isSome ?_
  simp only [fU, fV, Bool.false_eq_true, ↓reduceIte] at hcf ⊢
  have ep : ffr (⟨c, 0, w, V⟩ : Box) (false, true) false (c, py) = (0, V - (py + 1)) := by
    simp [ffr]
  have ex : ffr (⟨c, 0, w, V⟩ : Box) (false, true) false x = (x.1 - c, V - (x.2 + 1)) := by
    simp [ffr]
  rw [ep, ex] at hcf ⊢
  simp only [Box.mem] at hx
  unfold lsCan
  dsimp only
  have hg : (boxO w V).mem (0, V - (py + 1)) ∧ (boxO w V).mem (x.1 - c, V - (x.2 + 1)) := by
    simp only [boxO, Box.mem]; omega
  simp only [hg, and_self, not_true_eq_false, ↓reduceIte]
  refine orElse_isSome (Or.inr (orElse_isSome (Or.inl ?_)))
  exact lsTop_some (fun B a b hb hi => lcGo_complete _ _ _ _ (by omega) hi) hw hwV (by simp; omega)
    (by simp only [boxO, Box.mem]; omega) hcf (by simp only; omega)
    (by simp only [Prod.mk.injEq]; omega)

/-- Column of the column split: `U / 2`, minus one when that makes the left
column even while `V` is odd. -/
def colC (U V : ℕ) : ℕ := if V % 2 = 1 ∧ (U / 2) % 2 = 1 then U / 2 - 1 else U / 2

theorem colC_facts (U V : ℕ) : (colC U V = U / 2 ∨ colC U V = U / 2 - 1) ∧
    (V % 2 = 1 → colC U V % 2 = 0) ∧ colC U V ∈ [U / 2, U / 2 + 1, U / 2 - 1] := by
  unfold colC; split_ifs with h <;> simp <;> omega

theorem colS_nums {k U V c j2 x1 x2 T : ℕ} (hk : U + V ≤ k) (hU : 20 ≤ U) (hUV : 3 * U < V)
    (cf1 : c = U / 2 ∨ c = U / 2 - 1) (hj2 : j2 = V - 1 ∨ j2 = V - 2) (hx1' : x1 < 0 + U)
    (hx2' : x2 < 0 + V) (hx1 : U / 2 ≤ x1) (hx2 : x2 < max 8 ((U + 2) / 3) + 3)
    (hT : 3 * (U - c) - abL (U - c) ≤ T) :
    c + (U - c) + V ≤ k ∧ 1 ≤ c ∧ 4 ≤ U - c ∧ 3 * (U - c) < V ∧ V ≤ j2 + 2 ∧ j2 < V ∧
    c ≤ x1 ∧ x1 < c + (U - c) ∧ x2 + 2 ≤ T := by
  unfold abL at hT
  omega

set_option maxHeartbeats 1000000 in
theorem colS_some {k U V : ℕ} {p x : Cell} (hk : U + V ≤ k) (hU : 20 ≤ U) (hUV : 3 * U < V)
    (hp : p.1 + p.2 ≤ 1) (hx : (boxO U V).mem x) (hc : Compat (boxO U V) p x)
    (hx1 : U / 2 ≤ x.1) (hx2 : x.2 < max 8 ((U + 2) / 3) + 3) :
    ([U / 2, U / 2 + 1, U / 2 - 1].findSome? fun c =>
      if c ≤ x.1 ∧ 4 ≤ c ∧ c + 4 ≤ U then
        (lcGo (k + 1) ⟨0, 0, c, V⟩ p (pickC (c - 1, V - 1) (c - 1, V - 2) (needC ⟨0, 0, c, V⟩ p))).bind
          fun P1 => (lsGo1 k ⟨c, 0, U - c, V⟩
            (c, (pickC (c - 1, V - 1) (c - 1, V - 2) (needC ⟨0, 0, c, V⟩ p)).2) x).map fun P2 => P1 ++ P2
      else none).isSome := by
  obtain ⟨cf1, cf2, cf3⟩ := colC_facts U V
  rw [List.findSome?_isSome_iff]
  refine ⟨colC U V, cf3, ?_⟩
  generalize colC U V = c at cf1 cf2
  have hcc : c ≤ x.1 ∧ 4 ≤ c ∧ c + 4 ≤ U := by omega
  simp only [hcc, and_self, ↓reduceIte]
  have hLe : evenB (⟨0, 0, c, V⟩ : Box) := by
    unfold evenB; simp only
    by_cases hV : V % 2 = 1
    · have := cf2 hV; rw [Nat.mul_mod, this]; simp
    · have : V % 2 = 0 := by omega
      rw [Nat.mul_mod, this]; simp
  generalize hj : pickC (c - 1, V - 1) (c - 1, V - 2) (needC ⟨0, 0, c, V⟩ p) = j
  have hjc : col j = 1 - col p := by
    rw [← hj]; unfold needC; simp only [hLe, ↓reduceIte]
    exact col_pickC (by simp only [col]; omega) (by have := col_lt p; omega)
  have hj1 : j.1 = c - 1 := by rw [← hj]; exact pickC_fst _ _ _ _
  have hj2 : j.2 = V - 1 ∨ j.2 = V - 2 := by rw [← hj]; unfold pickC; split_ifs <;> simp
  obtain ⟨c1, c2⟩ := hc
  obtain ⟨p1, p2⟩ := p
  obtain ⟨x1, x2⟩ := x
  obtain ⟨j1, j2⟩ := j
  have tf := topH_facts (U := U - c) (V := V) (by omega) (by omega)
  simp only [boxO, Box.mem] at hx c1 c2
  simp only [col] at hjc hj1 hj2 hp c1 c2 hx1 hx2 ⊢
  have hodd : ¬ (c % 2 = 1 ∧ V % 2 = 1) := by
    intro h; unfold evenB at hLe; simp only at hLe; rw [Nat.mul_mod, h.1, h.2] at hLe; simp at hLe
  have hcR : Compat ⟨c, 0, U - c, V⟩ (c, j2) (x1, x2) := by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · simp only at h
      have hb := c1 ⟨by omega, h.2⟩
      simp only [col]; omega
    · simp only at h
      have hb : ¬ (U % 2 = 1 ∧ V % 2 = 1) := fun h' => h ⟨by omega, h'.2⟩
      have := c2 hb
      simp only [col]; omega
  obtain ⟨-, -, -, t4, -⟩ := tf
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ :=
    colS_nums hk hU hUV cf1 hj2 hx.2.1 hx.2.2.2 hx1 hx2 t4
  have hR : (lsGo1 k ⟨c, 0, U - c, V⟩ (c, j2) (x1, x2)).isSome :=
    @lsGoR_some k c (U - c) V j2 (x1, x2) a1 a2 a3 a4 a5 a6 ⟨a7, a8, by simp, by simp only; omega⟩ a9 hcR
  refine bind_isSome (lcGo_complete _ _ _ _ (by dsimp only; omega) ?_)
    (fun P1 _ => map_isSome hR)
  · refine ⟨by dsimp only; omega, by dsimp only; omega,
      ⟨fun h => absurd h hodd, fun _ => by simp only [col]; omega⟩, (false, false), (true, true), by simp,
      ⟨by dsimp only [Box.mem]; omega, by dsimp only [cond]; omega⟩,
      ⟨by dsimp only [Box.mem]; omega, by dsimp only [cond]; omega⟩, ?_⟩
    by_cases h3 : V ≤ 3 * c
    · exact Or.inl ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩
    · exact Or.inr (Or.inr (Or.inl ⟨by dsimp only; omega, by simp⟩))

/-! ## Long one-interior jobs: the selection rule -/

theorem mir_facts {U V : ℕ} {q : Cell} (_hq : (boxO U V).mem q) :
    ffr (boxO U V) (true, false) false q = (U - (q.1 + 1), q.2) := by
  simp [ffr, boxO]

set_option maxHeartbeats 1000000 in
/-- A long one-interior job in its frame always succeeds: the five steps of
`lsCan` cover all positions of `x` (corner, top, ring below, ring with `p` in
the box, column split). -/
theorem lsCan_some {k U V : ℕ} {p x : Cell} (hk : U + V ≤ k) (hU : 20 ≤ U) (hUV : 3 * U < V)
    (hp : p.1 + p.2 ≤ 1) (hx : (boxO U V).mem x) (hpx : p ≠ x) (hc : Compat (boxO U V) p x) :
    (lsCan (lcGo (k + 1)) (lsGo1 k) (k + 1) U V p x).isSome := by
  have hpm : (boxO U V).mem p := by simp only [boxO, Box.mem]; omega
  have tf := topH_facts (U := U) (V := V) (by omega) hUV
  unfold lsCan
  dsimp only
  simp only [hpm, hx, and_self, not_true_eq_false, ↓reduceIte]
  have hxm := hx
  simp only [boxO, Box.mem] at hxm
  -- 1. x next to a corner other than p's
  by_cases hA : ∃ kx, kx ≠ (false, false) ∧ NearC (boxO U V) kx x
  · refine orElse_isSome (Or.inl ?_)
    obtain ⟨kx, hkx, hnx⟩ := hA
    have hn : (nearK (boxO U V) x).isSome := by
      obtain ⟨k2, hk2, -⟩ := nearK_complete ⟨kx, hnx⟩; simp [hk2]
    simp only [hn, ↓reduceIte]
    refine lcGo_complete _ _ _ _ (by simp only [boxO]; omega) ⟨by simp only [boxO]; omega,
      by simp only [boxO]; omega, hc, (false, false), kx, hkx.symm,
      ⟨hpm, by simp only [cond, boxO]; omega⟩, hnx, Or.inr (Or.inl (by simp only [boxO]; omega))⟩
  refine orElse_isSome (Or.inr ?_)
  -- 2. the top step
  by_cases hB : V - topH U V ≤ x.2 ∧ ¬ (x = (U - 1, V - topH U V) ∧ (U * V) % 2 = 1)
  · exact orElse_isSome (Or.inl (lsTop_some (fun B a b hb hi => lcGo_complete _ _ _ _ (by omega) hi)
      (by omega) hUV hp hx hc hB.1 hB.2))
  refine orElse_isSome (Or.inr ?_)
  have hxt0 : max 8 ((U + 2) / 3) + 3 ≤ x.2 → x.2 + 3 * U ≤ V + 4 := by
    intro hC0
    obtain ⟨t1, t2, t3, t4, -, -, -, t8⟩ := tf
    by_cases h : V - topH U V ≤ x.2
    · have : x = (U - 1, V - topH U V) ∧ (U * V) % 2 = 1 := by
        by_contra hh; exact hB ⟨h, hh⟩
      have h2 := congrArg Prod.snd this.1
      simp only at h2
      generalize topH U V = T at t1 t2 t3 t4 t8 h2; unfold abL at t1 t4 t8; omega
    · generalize topH U V = T at t1 t2 t3 t4 t8 h; unfold abL at t1 t4 t8; omega
  by_cases hC : max 8 ((U + 2) / 3) + 3 ≤ x.2
  · -- 3. the ring with a corner job below (branch 4)
    have hxt := hxt0 hC
    refine orElse_isSome (Or.inr (orElse_isSome (Or.inl ?_)))
    refine map_isSome ?_
    by_cases hm : U / 2 ≤ x.1
    · simp only [hm, decide_true, ↓reduceIte]
      have hc' : Compat (boxO U V) (ffr (boxO U V) (true, false) false p)
          (ffr (boxO U V) (true, false) false x) := compat_ffr (true, false) false hpm hx hc
      have ep := mir_facts hpm
      have ex := mir_facts hx
      generalize ffr (boxO U V) (true, false) false p = p2 at hc' ep ⊢
      generalize ffr (boxO U V) (true, false) false x = x2 at hc' ex ⊢
      subst ep ex
      exact ringB_some hk hU hUV ⟨by simp only; omega, Or.inr (by simp only; omega)⟩
        (by simp only; omega) (by simp only [boxO, Box.mem]; omega) hc' (by simp only; omega)
        (by simp only; omega) (by simp only; omega)
    · simp only [hm, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact ringB_some hk hU hUV ⟨by omega, Or.inl hp⟩ (by omega) hx hc (by omega) hC hxt
  · by_cases hD : x.1 < U / 2
    · -- 4. the ring with p in the box (branch 3)
      exact orElse_isSome (Or.inl (ring0_some hk hU hUV hp hx hpx hc hD (by omega)))
    · -- 5. the column split (branch 5)
      exact orElse_isSome (Or.inr (orElse_isSome (Or.inr
        (colS_some hk hU hUV hp hx hc (by omega) (by omega)))))

/-! ## Long one-interior jobs: completeness -/

/-- Invariant of a long one-interior job: `p` next to a corner, `x` any other
compatible cell, and the short side at least 20 unless the box has aspect at
most 3. -/
def InvLS (B : Box) (p x : Cell) : Prop :=
  4 ≤ B.w ∧ 4 ≤ B.h ∧ B.mem x ∧ x ≠ p ∧ Compat B p x ∧ (∃ k, NearC B k p) ∧
    (ShapeOK B ∨ 20 ≤ min B.w B.h)

theorem ls_frame {B : Box} {p : Cell} {k : Bool × Bool} (hw : 20 ≤ B.w) (hh : 20 ≤ B.h)
    (hns : ¬ ShapeOK B) (hk : NearC B k p) :
    20 ≤ fU B (lsw B) ∧ 3 * fU B (lsw B) < fV B (lsw B) ∧
    (ffr B k (lsw B) p).1 + (ffr B k (lsw B) p).2 ≤ 1 := by
  obtain ⟨x0, y0, w, h⟩ := B
  obtain ⟨p1, p2⟩ := p
  obtain ⟨k1, k2⟩ := k
  obtain ⟨hm, hk⟩ := hk
  simp only [Box.mem, ShapeOK] at hm hk hns hw hh
  by_cases hs : h < w
  · have hsw : lsw ⟨x0, y0, w, h⟩ = true := by simp [lsw, hs]
    rw [hsw]
    cases k1 <;> cases k2 <;> simp only [ffr, fU, fV, cond, ↓reduceIte] at hk ⊢ <;>
      omega
  · have hsw : lsw ⟨x0, y0, w, h⟩ = false := by simp [lsw, hs]
    rw [hsw]
    cases k1 <;> cases k2 <;> simp only [ffr, fU, fV, cond, Bool.false_eq_true, ↓reduceIte] at hk ⊢ <;>
      omega

/-- **Long one-interior jobs always succeed** under `InvLS`, with fuel above
the box's half-perimeter. -/
theorem lsGo_complete : ∀ n (B : Box) (p x : Cell), B.w + B.h < n → InvLS B p x →
    (lsGo n B p x).isSome := by
  intro n B p x hn hi
  obtain ⟨hw, hh, hx, hne, hc, ⟨k0, hk0⟩, h3⟩ := hi
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  simp only [lsGo]
  by_cases hs : ShapeOK B
  · simp only [hs, ↓reduceIte]
    exact onePath_complete ⟨hs, hx, hne, hc, k0, hk0⟩
  simp only [hs, ↓reduceIte, hx, not_true_eq_false]
  have h20 : 20 ≤ min B.w B.h := h3.resolve_left hs
  obtain ⟨k, hk, hk'⟩ := nearK_complete ⟨k0, hk0⟩
  rw [hk]
  simp only
  obtain ⟨g1, g2, g3⟩ := ls_frame (by omega) (by omega) hs hk'
  have hUV : fU B (lsw B) + fV B (lsw B) = B.w + B.h := by unfold fU fV; split_ifs <;> omega
  have hpm := hk'.1
  have hx' := ffr_mem (k := k) (sw := lsw B) hx
  have hpx' : ffr B k (lsw B) p ≠ ffr B k (lsw B) x := by
    intro he; apply hne
    rw [← fto_ffr (k := k) (sw := lsw B) hx, ← fto_ffr (k := k) (sw := lsw B) hpm, he]
  exact map_isSome (lsCan_some (k := n') (by omega) g1 g2 g3 hx' hpx' (compat_ffr k (lsw B) hpm hx hc))

end StGilbert.Long
