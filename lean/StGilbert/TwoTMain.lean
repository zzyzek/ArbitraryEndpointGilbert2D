/-
SPDX-License-Identifier: CC0-1.0
Dedicated to the public domain under CC0 1.0 Universal.
-/
import StGilbert.TwoTWit

/-!
# Both ends interior: the rules never fall back on large boxes

`tCan_complete`: on a box with both sides at least 20 and aspect at most
9/4, for any two distinct colour-compatible ends with `t` not within
distance 1 of a corner, the T rules (`tCan`) return a path.

The witness, in order:

* a sep at a cut at least two columns from both ends (either direction);
* otherwise the facts `XR` hold in both directions (`xr_of_nosep`), and the
  arithmetic core (`core`) gives a zoom with the closed-form sizes `zc0`,
  `zr0` (split `false` if `U ≥ V`, split `true` otherwise, in the corner
  frame nearest the ends), or a U-turn with the cut `uCut` and the row `ur`
  (frame with the ends right of the cut, transposed if `U < V`).
-/

namespace StGilbert.Two

/-! ## Frames -/

theorem tRun_sep (n U V : ℕ) (s t : Cell) (sw : Bool) (c j : ℕ) :
    (tRun n U V s t (.sep sw c j)).isSome =
      (tSep (fU (boxO U V) sw) (fV (boxO U V) sw) (ffr (boxO U V) (false, false) sw s)
        (ffr (boxO U V) (false, false) sw t) c j).isSome := by
  simp [tRun, TStep.frame]

theorem tRun_zoom (n U V : ℕ) (s t : Cell) (k : Bool × Bool) (c r : ℕ) (sp a : Bool) :
    (tRun n U V s t (.zoom k c r sp a)).isSome =
      (tZoom n U V (ffr (boxO U V) k false s) (ffr (boxO U V) k false t) c r sp a).isSome := by
  simp [tRun, TStep.frame, fU, fV, boxO]

theorem tRun_uturn (n U V : ℕ) (s t : Cell) (k : Bool × Bool) (sw : Bool) (c r : ℕ) (a : Bool) :
    (tRun n U V s t (.uturn k sw c r a)).isSome =
      (tUturn (fU (boxO U V) sw) (fV (boxO U V) sw) (ffr (boxO U V) k sw s)
        (ffr (boxO U V) k sw t) c r a).isSome := by
  simp [tRun, TStep.frame]

theorem ffr_o (U V : ℕ) (kx ky : Bool) (x y : ℕ) :
    ffr (boxO U V) (kx, ky) false (x, y) = (cond kx (U - (x + 1)) x, cond ky (V - (y + 1)) y) := by
  simp [ffr, boxO]

theorem ffr_t (U V : ℕ) (k : Bool × Bool) (p : Cell) :
    ffr (boxO U V) k true p = (ffr (boxO U V) k false p).swap := by
  simp [ffr]

theorem fU_o (U V : ℕ) (sw : Bool) : fU (boxO U V) sw = if sw then V else U := by
  cases sw <;> rfl

theorem fV_o (U V : ℕ) (sw : Bool) : fV (boxO U V) sw = if sw then U else V := by
  cases sw <;> rfl

/-- Not within distance 1 of corner `k`: in the frame of `k`, not within
distance 1 of `(0,0)`. -/
theorem far_frame {U V x y : ℕ} {kx ky : Bool} (hx : x < U) (hy : y < V)
    (h : ¬ NearC (boxO U V) (kx, ky) (x, y)) :
    2 ≤ (ffr (boxO U V) (kx, ky) false (x, y)).1 + (ffr (boxO U V) (kx, ky) false (x, y)).2 := by
  rw [ffr_o]
  unfold NearC at h
  simp only [boxO, Box.mem] at h
  cases kx <;> cases ky <;> simp only [Bool.cond_true, Bool.cond_false] at h ⊢ <;> omega

theorem compat_frame {U V sx sy tx ty : ℕ} {kx ky : Bool} (hs : sx < U ∧ sy < V) (ht : tx < U ∧ ty < V)
    (hc : Compat (boxO U V) (sx, sy) (tx, ty)) :
    Compat (boxO U V) (ffr (boxO U V) (kx, ky) false (sx, sy)) (ffr (boxO U V) (kx, ky) false (tx, ty)) := by
  rw [ffr_o, ffr_o]
  unfold Compat at hc ⊢
  simp only [boxO, col] at hc ⊢
  obtain ⟨c1, c2⟩ := hc
  refine ⟨fun hh => ?_, fun hh => ?_⟩
  · have := c1 hh
    cases kx <;> cases ky <;> simp only [Bool.cond_true, Bool.cond_false] <;> omega
  · have := c2 hh
    cases kx <;> cases ky <;> simp only [Bool.cond_true, Bool.cond_false] <;> omega

/-! ## No sep -/

/-- No sep at a vertical cut gives the facts `XR`. -/
theorem xr_of_nosep {U V : ℕ} {s t : Cell} (hV : 20 ≤ V) (h9 : 4 * U ≤ 9 * V)
    (hs : s.1 < U) (ht : t.1 < U) (h : ∀ c, ¬ SepOK U V s t c) :
    XR U V (min s.1 t.1) (max s.1 t.1) := by
  obtain ⟨sx, sy⟩ := s
  obtain ⟨tx, ty⟩ := t
  simp only at hs ht ⊢
  have hm1 := min_le_left sx tx
  have hm2 := min_le_right sx tx
  have hm3 : min sx tx = sx ∨ min sx tx = tx := by
    rcases min_cases sx tx with e | e <;> [left; right] <;> exact e.1
  have hM1 := le_max_left sx tx
  have hM2 := le_max_right sx tx
  have hM3 : max sx tx = sx ∨ max sx tx = tx := by
    rcases max_cases sx tx with e | e <;> [left; right] <;> exact e.1
  have hMm : min sx tx + max sx tx = sx + tx := by omega
  generalize min sx tx = lx at hm1 hm2 hm3 hMm ⊢
  generalize max sx tx = hx at hM1 hM2 hM3 hMm ⊢
  have hc0 := le_max_left (lx + 2) (cd3 V)
  have hc0' := le_max_right (lx + 2) (cd3 V)
  have hc0c : max (lx + 2) (cd3 V) = lx + 2 ∨ max (lx + 2) (cd3 V) = cd3 V := by
    rcases max_cases (lx + 2) (cd3 V) with e | e <;> [left; right] <;> exact e.1
  have h0 := h (max (lx + 2) (cd3 V))
  have h1 := h (max (lx + 2) (cd3 V) + 1)
  unfold XR
  generalize max (lx + 2) (cd3 V) = c0 at hc0 hc0' hc0c h0 h1 ⊢
  unfold SepOK ShapeOK at h0 h1
  simp only at h0 h1
  unfold cd3 at hc0' hc0c ⊢
  constructor
  · rcases hc0c with e | e <;> omega
  · intro e1 e2
    rcases hc0c with e | e <;> omega

/-- `XR` is symmetric under the mirror `x ↦ U - 1 - x`. -/
theorem xr_mirror {U V lx hx : ℕ} (hl : lx ≤ hx) (hh : hx < U) (h : XR U V lx hx) :
    XR U V (U - 1 - hx) (U - 1 - lx) := by
  unfold XR at h ⊢
  obtain ⟨h1, h2⟩ := h
  have hc0c : max (lx + 2) (cd3 V) = lx + 2 ∨ max (lx + 2) (cd3 V) = cd3 V := by
    rcases max_cases (lx + 2) (cd3 V) with e | e <;> [left; right] <;> exact e.1
  have hc0 := le_max_left (lx + 2) (cd3 V)
  have hc0' := le_max_right (lx + 2) (cd3 V)
  have hd0c : max (U - 1 - hx + 2) (cd3 V) = U - 1 - hx + 2 ∨ max (U - 1 - hx + 2) (cd3 V) = cd3 V := by
    rcases max_cases (U - 1 - hx + 2) (cd3 V) with e | e <;> [left; right] <;> exact e.1
  have hd0 := le_max_left (U - 1 - hx + 2) (cd3 V)
  have hd0' := le_max_right (U - 1 - hx + 2) (cd3 V)
  generalize max (lx + 2) (cd3 V) = c0 at hc0c hc0 hc0' h2
  generalize max (U - 1 - hx + 2) (cd3 V) = d0 at hd0c hd0 hd0' ⊢
  generalize cd3 V = a at *
  constructor
  · omega
  · intro e1 e2
    rcases hc0c with e | e <;> rcases hd0c with f | f <;> omega

/-! ## The U-turn cut -/

/-- The U-turn cut in its frame: the largest cut at most `c0` with the
parity of `U` (even box) or even (odd box), moved 2 left if an end is on a
port. -/
def uCut (U V : ℕ) (o : Bool) (s t : Cell) : ℕ :=
  let c0 := min (min s.1 t.1) (U - uwmin V)
  let c1 := if c0 % 2 = (if o then 0 else U % 2) then c0 else c0 - 1
  if (s.1 = c1 ∧ (s.2 ≤ 1 ∨ V ≤ s.2 + 2)) ∨ (t.1 = c1 ∧ (t.2 ≤ 1 ∨ V ≤ t.2 + 2)) then c1 - 2 else c1

theorem uCut_facts (U V : ℕ) (o : Bool) (s t : Cell) :
    min (min s.1 t.1) (U - uwmin V) ≤ uCut U V o s t + 3 ∧ uCut U V o s t ≤ min (min s.1 t.1) (U - uwmin V) ∧
    (4 ≤ uCut U V o s t → uCut U V o s t % 2 = (if o then 0 else U % 2) ∧
      ¬ (s.1 = uCut U V o s t ∧ (s.2 ≤ 1 ∨ V ≤ s.2 + 2)) ∧
      ¬ (t.1 = uCut U V o s t ∧ (t.2 ≤ 1 ∨ V ≤ t.2 + 2))) := by
  unfold uCut
  have hm1 := min_le_left (min s.1 t.1) (U - uwmin V)
  have hm2 := min_le_left s.1 t.1
  have hm3 := min_le_right s.1 t.1
  generalize min (min s.1 t.1) (U - uwmin V) = c0 at hm1 ⊢
  generalize min s.1 t.1 = lx at hm1 hm2 hm3 ⊢
  have hw : (if o then 0 else U % 2) < 2 := by split_ifs <;> omega
  generalize (if o then 0 else U % 2) = want at hw ⊢
  simp only
  split_ifs with h1 h2 h2 <;> omega

/-! ## Each step gives a path through `tCan` -/

theorem ffr_ne {U V : ℕ} {k : Bool × Bool} {sw : Bool} {s t : Cell} (hs : (boxO U V).mem s)
    (ht : (boxO U V).mem t) (hst : s ≠ t) : ffr (boxO U V) k sw s ≠ ffr (boxO U V) k sw t := by
  intro e
  have := congrArg (fto (boxO U V) k sw) e
  rw [fto_ffr hs, fto_ffr ht] at this
  exact hst this

theorem tCan_sepx {U V : ℕ} {s t : Cell} {c : ℕ} (hs : (boxO U V).mem s) (ht : (boxO U V).mem t)
    (hc : Compat (boxO U V) s t) (h : SepOK U V s t c) : (tCan U V s t).isSome := by
  have hsome := tSep_of_ok hs ht hc h
  have hcu : c ∈ tCuts U := by
    obtain ⟨-, hL, hR, -⟩ := h
    unfold ShapeOK at hL hR
    simp only at hL hR
    exact mem_tCuts hL.1 (by omega)
  have hj := sepJ_le (U := U) (V := V) (s := s) (t := t) (c := c)
  apply tCan_of_step hs ht (sep_mem (sw := false) (j := sepJ U V s t c) hcu (by simp only [Bool.false_eq_true, ↓reduceIte]; omega))
  rw [tRun_sep]
  simpa [fU, fV, boxO, ffr] using hsome

theorem tCan_sepy {U V : ℕ} {s t : Cell} {c : ℕ} (hs : (boxO U V).mem s) (ht : (boxO U V).mem t)
    (hc : Compat (boxO U V) s t) (h : SepOK V U s.swap t.swap c) : (tCan U V s t).isSome := by
  have hs' : (boxO V U).mem s.swap := by simp only [boxO, Box.mem, Prod.fst_swap, Prod.snd_swap] at hs ⊢; omega
  have ht' : (boxO V U).mem t.swap := by simp only [boxO, Box.mem, Prod.fst_swap, Prod.snd_swap] at ht ⊢; omega
  have hsome := tSep_of_ok hs' ht' (compat_swap hc) h
  have hcu : c ∈ tCuts V := by
    obtain ⟨-, hL, hR, -⟩ := h
    unfold ShapeOK at hL hR
    simp only at hL hR
    exact mem_tCuts hL.1 (by omega)
  have hj := sepJ_le (U := V) (V := U) (s := s.swap) (t := t.swap) (c := c)
  apply tCan_of_step hs ht (sep_mem (sw := true) (j := sepJ V U s.swap t.swap c) hcu (by simp only [↓reduceIte]; omega))
  rw [tRun_sep]
  have e1 : ffr (boxO U V) (false, false) true s = s.swap := by cases s; simp [ffr, boxO]
  have e2 : ffr (boxO U V) (false, false) true t = t.swap := by cases t; simp [ffr, boxO]
  rw [e1, e2]
  simpa [fU, fV, boxO] using hsome

theorem zoom_not44 {V X Y : ℕ} (hV : 20 ≤ V) : ¬ (zc0 V X Y = 4 ∧ zr0 V X Y = 4) := by
  have hc := zc0_facts V X Y
  have hr := zr0_facts V X Y
  generalize zc0 V X Y = c at hc hr
  generalize zr0 V X Y = r at hr
  unfold cd3 at hc hr
  omega

/-- The zoom with split `false` in the frame of corner `k`. -/
theorem tCan_zoom0 {U V X Y : ℕ} {s t : Cell} (k : Bool × Bool) (hV : 20 ≤ V)
    (hs : (boxO U V).mem s) (ht : (boxO U V).mem t) (hst : s ≠ t) (hc : Compat (boxO U V) s t)
    (ft : ¬ NearC (boxO U V) k t)
    (hX : (ffr (boxO U V) k false s).1 ≤ X ∧ (ffr (boxO U V) k false t).1 ≤ X)
    (hY : (ffr (boxO U V) k false s).2 ≤ Y ∧ (ffr (boxO U V) k false t).2 ≤ Y)
    (hZ : ZC0 U V (zc0 V X Y) (zr0 V X Y)) : (tCan U V s t).isSome := by
  have hne := ffr_ne (k := k) (sw := false) hs ht hst
  obtain ⟨sx, sy⟩ := s
  obtain ⟨tx, ty⟩ := t
  obtain ⟨kx, ky⟩ := k
  have hs0 := hs
  have ht0 := ht
  simp only [boxO, Box.mem] at hs ht
  have ft' := far_frame (by omega) (by omega) ft
  have hcf := compat_frame (kx := kx) (ky := ky) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hc
  have hcz := zc0_facts V X Y
  have hrz := zr0_facts V X Y
  have hZ' := hZ
  obtain ⟨hU4, hV4, -, -, -⟩ := hZ'
  rw [ffr_o] at hne hcf hX hY
  rw [ffr_o] at hne ft' hcf hX hY
  obtain ⟨a, ha⟩ := zoom0_valid (n := U + V + 1) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    hcz.2.2.1 hZ hne ft' (by omega) (zoom_not44 hV) hcf
  apply tCan_of_step hs0 ht0 (zoom_mem (k := (kx, ky)) (sp := false) (a := a)
    (mem_tCuts (by omega) hU4) (mem_tCuts (by omega) hV4))
  rw [tRun_zoom, ffr_o, ffr_o]
  exact ha

/-- The zoom with split `true` in the frame of corner `k`: the sizes of
the transposed job. -/
theorem tCan_zoom1 {U V X Y : ℕ} {s t : Cell} (k : Bool × Bool) (hU : 20 ≤ U)
    (hs : (boxO U V).mem s) (ht : (boxO U V).mem t) (hst : s ≠ t) (hc : Compat (boxO U V) s t)
    (ft : ¬ NearC (boxO U V) k t)
    (hX : (ffr (boxO U V) k false s).1 ≤ X ∧ (ffr (boxO U V) k false t).1 ≤ X)
    (hY : (ffr (boxO U V) k false s).2 ≤ Y ∧ (ffr (boxO U V) k false t).2 ≤ Y)
    (hZ : ZC0 V U (zc0 U Y X) (zr0 U Y X)) : (tCan U V s t).isSome := by
  have hne := ffr_ne (k := k) (sw := false) hs ht hst
  obtain ⟨sx, sy⟩ := s
  obtain ⟨tx, ty⟩ := t
  obtain ⟨kx, ky⟩ := k
  have hs0 := hs
  have ht0 := ht
  simp only [boxO, Box.mem] at hs ht
  have ft' := far_frame (by omega) (by omega) ft
  have hcf := compat_frame (kx := kx) (ky := ky) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hc
  have hcz := zc0_facts U Y X
  have hrz := zr0_facts U Y X
  have hZ' := hZ
  obtain ⟨hV4, hU4, -, -, -⟩ := hZ'
  have h44 : ¬ (zr0 U Y X = 4 ∧ zc0 U Y X = 4) := fun e => zoom_not44 hU ⟨e.2, e.1⟩
  rw [ffr_o] at hne hcf hX hY
  rw [ffr_o] at hne ft' hcf hX hY
  obtain ⟨a, ha⟩ := zoom1_valid (n := U + V + 1) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    hcz.2.2.1 hZ hne ft' (by omega) h44 hcf
  apply tCan_of_step hs0 ht0 (zoom_mem (k := (kx, ky)) (sp := true) (a := a)
    (mem_tCuts (by omega) hU4) (mem_tCuts (by omega) hV4))
  rw [tRun_zoom, ffr_o, ffr_o]
  exact ha

theorem tCan_uturn {U V : ℕ} {s t : Cell} (k : Bool × Bool) (sw : Bool) {c r : ℕ} {a : Bool}
    (hs : (boxO U V).mem s) (ht : (boxO U V).mem t)
    (h : (tUturn (if sw then V else U) (if sw then U else V) (ffr (boxO U V) k sw s)
      (ffr (boxO U V) k sw t) c r a).isSome)
    (hc : c ∈ tCuts (if sw then V else U)) (hr : r ∈ tCuts (if sw then U else V)) :
    (tCan U V s t).isSome :=
  tCan_of_step hs ht (uturn_mem hc hr) (by rw [tRun_uturn, fU_o, fV_o]; exact h)

/-- The U-turn in its frame (box `U × V`, ends right of the cut): from the
size conditions for every cut within 3 below `c0`, the cut `uCut`, the row
`ur` and the bit of the lower end give a path. -/
theorem uturn_canon {U V sx sy tx ty X : ℕ} (o : Bool) (ho : o = true ↔ (U % 2 = 1 ∧ V % 2 = 1))
    (hs : sx < U ∧ sy < V) (ht : tx < U ∧ ty < V) (hcol : Compat (boxO U V) (sx, sy) (tx, ty))
    (hX : min sx tx = U - 1 - X)
    (hUC : ∀ cu, min (U - 1 - X) (U - uwmin V) ≤ cu + 3 → cu ≤ min (U - 1 - X) (U - uwmin V) →
      UC U V (U - 1 - X) (max sy ty) cu (ur o V (min sy ty) (U - cu))) :
    ∃ c r a, (tUturn U V (sx, sy) (tx, ty) c r a).isSome ∧ c ∈ tCuts U ∧ r ∈ tCuts V := by
  have hcf := uCut_facts U V o (sx, sy) (tx, ty)
  simp only at hcf
  rw [hX] at hcf
  generalize uCut U V o (sx, sy) (tx, ty) = c at hcf
  have hU := hUC c hcf.1 hcf.2.1
  have hr := ur_facts o V (min sy ty) (U - c)
  generalize ur o V (min sy ty) (U - c) = r at hU hr
  obtain ⟨h4, hcV, hcl, hrh, hB0, hB1⟩ := hU
  have hpar := hcf.2.2 h4
  have hm1 := min_le_left sx tx
  have hm2 := min_le_right sx tx
  have hy1 := min_le_left sy ty
  have hy2 := min_le_right sy ty
  have hy3 : min sy ty = sy ∨ min sy ty = ty := by
    rcases min_cases sy ty with e | e <;> [left; right] <;> exact e.1
  have hY1 := le_max_left sy ty
  have hY2 := le_max_right sy ty
  have hY3 : max sy ty = sy ∨ max sy ty = ty := by
    rcases max_cases sy ty with e | e <;> [left; right] <;> exact e.1
  have hB0' := hB0
  have hB1' := hB1
  unfold Sh at hB0' hB1'
  refine ⟨c, r, if o then false else decide (col (if sy < r then ((sx, sy) : Cell) else (tx, ty)) = 1),
    ?_, mem_tCuts h4 (by omega), mem_tCuts hr.2.1 (by omega)⟩
  apply uturn_valid hcV hB0 hB1 ⟨by omega, hs.1, hs.2⟩ ⟨by omega, ht.1, ht.2⟩ (by omega)
    hpar.2.1 hpar.2.2 ?_ ?_ hcol
  · intro hodd
    have e : o = true := ho.2 hodd
    have hp := hpar.1
    rw [e] at hp
    simp only [↓reduceIte] at hp
    exact ⟨hp, hr.2.2.2.2.2.2 e, by rw [e]; rfl⟩
  · intro hev
    have e : o = false := by
      cases o
      · rfl
      · exact absurd (ho.1 rfl) hev
    have hp := hpar.1
    rw [e] at hp
    simp only [Bool.false_eq_true, ↓reduceIte] at hp
    refine ⟨by omega, ?_⟩
    rw [e]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have := col_lt (if sy < r then ((sx, sy) : Cell) else (tx, ty))
    by_cases hh : col (if sy < r then ((sx, sy) : Cell) else (tx, ty)) = 1
    · simp only [hh, decide_true, ↓reduceIte]
    · simp only [hh, decide_false, Bool.false_eq_true, ↓reduceIte]; omega

/-! ## The main theorem -/

/-- One axis of the zoom's corner frame (flip iff the ends' centre is right
of the box's centre): the ends' extent `X`, the U-turn frame (the other
flip) and the regime facts in the frame. -/
theorem axis_facts {U V sx tx : ℕ} (hs : sx < U) (ht : tx < U) {kx : Bool} {X d : ℕ}
    (hk : kx = decide (U - 1 < min sx tx + max sx tx)) (hX : X = min (max sx tx) (U - 1 - min sx tx))
    (hd : d = max sx tx - min sx tx) :
    (cond kx (U - (sx + 1)) sx ≤ X ∧ cond kx (U - (tx + 1)) tx ≤ X) ∧
    min (cond (!kx) (U - (sx + 1)) sx) (cond (!kx) (U - (tx + 1)) tx) = U - 1 - X ∧
    d ≤ X ∧ 2 * X + 1 ≤ U + d ∧ (XR U V (min sx tx) (max sx tx) → XR U V (X - d) X) := by
  have hm1 := min_le_left sx tx
  have hm2 := min_le_right sx tx
  have hm3 : min sx tx = sx ∨ min sx tx = tx := by
    rcases min_cases sx tx with e | e <;> [left; right] <;> exact e.1
  have hM1 := le_max_left sx tx
  have hM2 := le_max_right sx tx
  have hM3 : max sx tx = sx ∨ max sx tx = tx := by
    rcases max_cases sx tx with e | e <;> [left; right] <;> exact e.1
  have hMm : min sx tx + max sx tx = sx + tx := by omega
  by_cases h : U - 1 < min sx tx + max sx tx
  · have e : kx = true := by rw [hk]; exact decide_eq_true h
    subst e
    have hX' : X = U - 1 - min sx tx := by rw [hX]; omega
    have hXd : X - d = U - 1 - max sx tx := by omega
    simp only [Bool.cond_true, Bool.cond_false, Bool.not_true]
    refine ⟨⟨by omega, by omega⟩, by rw [← hMm] at *; omega, by omega, by omega, fun hr => ?_⟩
    rw [hXd, hX']
    exact xr_mirror (by omega) (by omega) hr
  · have e : kx = false := by rw [hk]; exact decide_eq_false h
    subst e
    have hX' : X = max sx tx := by rw [hX]; omega
    have hXd : X - d = min sx tx := by omega
    simp only [Bool.cond_true, Bool.cond_false, Bool.not_false]
    refine ⟨⟨by omega, by omega⟩, by omega, by omega, by omega, fun hr => ?_⟩
    rw [hXd, hX']
    exact hr

/-- **The T rules never fall back on large boxes**: both sides at least 20,
aspect at most 9/4, two distinct colour-compatible ends, the end `t` not
within distance 1 of a corner. -/
theorem tCan_complete {U V : ℕ} {s t : Cell} (hU : 20 ≤ U) (hV : 20 ≤ V) (h1 : 4 * U ≤ 9 * V)
    (h2 : 4 * V ≤ 9 * U) (hs : (boxO U V).mem s) (ht : (boxO U V).mem t) (hst : s ≠ t)
    (hc : Compat (boxO U V) s t) (ft : ∀ k, ¬ NearC (boxO U V) k t) : (tCan U V s t).isSome := by
  by_cases hx : ∃ c, SepOK U V s t c
  · obtain ⟨c, h⟩ := hx
    exact tCan_sepx hs ht hc h
  by_cases hy : ∃ c, SepOK V U s.swap t.swap c
  · obtain ⟨c, h⟩ := hy
    exact tCan_sepy hs ht hc h
  have hx' : ∀ c, ¬ SepOK U V s t c := fun c h => hx ⟨c, h⟩
  have hy' : ∀ c, ¬ SepOK V U s.swap t.swap c := fun c h => hy ⟨c, h⟩
  obtain ⟨sx, sy⟩ := s
  obtain ⟨tx, ty⟩ := t
  have hs0 := hs
  have ht0 := ht
  simp only [boxO, Box.mem] at hs ht
  have XRx := xr_of_nosep hV h1 (s := (sx, sy)) (t := (tx, ty)) (by simp only; omega)
    (by simp only; omega) hx'
  have XRy := xr_of_nosep hU h2 (s := (sy, sx)) (t := (ty, tx)) (by simp only; omega)
    (by simp only; omega) hy'
  simp only at XRx XRy
  obtain ⟨ax1, ax2, ax3, ax4, ax5⟩ := axis_facts (U := U) (V := V) (sx := sx) (tx := tx) (by omega) (by omega)
    rfl rfl rfl
  obtain ⟨ay1, ay2, ay3, ay4, ay5⟩ := axis_facts (U := V) (V := U) (sx := sy) (tx := ty) (by omega)
    (by omega) rfl rfl rfl
  have hfx : (ffr (boxO U V) (decide (U - 1 < min sx tx + max sx tx),
      decide (V - 1 < min sy ty + max sy ty)) false (sx, sy)).1 ≤ min (max sx tx) (U - 1 - min sx tx) ∧
      (ffr (boxO U V) (decide (U - 1 < min sx tx + max sx tx),
      decide (V - 1 < min sy ty + max sy ty)) false (tx, ty)).1 ≤ min (max sx tx) (U - 1 - min sx tx) := by
    rw [ffr_o, ffr_o]; exact ax1
  have hfy : (ffr (boxO U V) (decide (U - 1 < min sx tx + max sx tx),
      decide (V - 1 < min sy ty + max sy ty)) false (sx, sy)).2 ≤ min (max sy ty) (V - 1 - min sy ty) ∧
      (ffr (boxO U V) (decide (U - 1 < min sx tx + max sx tx),
      decide (V - 1 < min sy ty + max sy ty)) false (tx, ty)).2 ≤ min (max sy ty) (V - 1 - min sy ty) := by
    rw [ffr_o, ffr_o]; exact ay1
  have hlh : min sy ty ≤ max sy ty := min_le_max
  have hlhx : min sx tx ≤ max sx tx := min_le_max
  by_cases hUV : V ≤ U
  · rcases core (decide (U % 2 = 1 ∧ V % 2 = 1)) (by simp) hV hUV h1 ax3 ax4 hlh
      (max_lt (by omega) (by omega)) (ax5 XRx) XRy with hZ | hUC
    · exact tCan_zoom0 _ hV hs0 ht0 hst hc (ft _) hfx hfy hZ
    · set kx := decide (U - 1 < min sx tx + max sx tx)
      have hcf := compat_frame (kx := !kx) (ky := false) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hc
      rw [ffr_o, ffr_o] at hcf
      simp only [Bool.cond_false] at hcf
      obtain ⟨c, r, a, hsome, hcu, hru⟩ := uturn_canon (U := U) (V := V)
        (sx := cond (!kx) (U - (sx + 1)) sx) (sy := sy) (tx := cond (!kx) (U - (tx + 1)) tx) (ty := ty)
        (decide (U % 2 = 1 ∧ V % 2 = 1)) (by simp)
        ⟨by cases kx <;> simp only [Bool.not_true, Bool.not_false, Bool.cond_true, Bool.cond_false] <;> omega, by omega⟩
        ⟨by cases kx <;> simp only [Bool.not_true, Bool.not_false, Bool.cond_true, Bool.cond_false] <;> omega, by omega⟩
        hcf ax2 hUC
      refine tCan_uturn (a := a) (!kx, false) false hs0 ht0 ?_ (by simpa using hcu) (by simpa using hru)
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ffr_o, ffr_o]
      simpa using hsome
  · have hVU : U ≤ V := by omega
    rcases core (decide (V % 2 = 1 ∧ U % 2 = 1)) (by simp) hU hVU h2 ay3 ay4 hlhx
      (max_lt (by omega) (by omega)) (ay5 XRy) XRx with hZ | hUC
    · exact tCan_zoom1 _ hU hs0 ht0 hst hc (ft _) hfx hfy hZ
    · set ky := decide (V - 1 < min sy ty + max sy ty)
      have hcf := compat_swap (compat_frame (kx := false) (ky := !ky) ⟨by omega, by omega⟩
        ⟨by omega, by omega⟩ hc)
      rw [ffr_o, ffr_o] at hcf
      simp only [Bool.cond_false, Prod.swap_prod_mk] at hcf
      obtain ⟨c, r, a, hsome, hcu, hru⟩ := uturn_canon (U := V) (V := U)
        (sx := cond (!ky) (V - (sy + 1)) sy) (sy := sx) (tx := cond (!ky) (V - (ty + 1)) ty) (ty := tx)
        (decide (V % 2 = 1 ∧ U % 2 = 1)) (by simp)
        ⟨by cases ky <;> simp only [Bool.not_true, Bool.not_false, Bool.cond_true, Bool.cond_false] <;> omega, by omega⟩
        ⟨by cases ky <;> simp only [Bool.not_true, Bool.not_false, Bool.cond_true, Bool.cond_false] <;> omega, by omega⟩
        hcf ay2 hUC
      refine tCan_uturn (a := a) (false, !ky) true hs0 ht0 ?_ (by simpa using hcu) (by simpa using hru)
      simp only [↓reduceIte]
      rw [ffr_t, ffr_t, ffr_o, ffr_o]
      simpa using hsome

end StGilbert.Two
