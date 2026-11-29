/-
SPDX-License-Identifier: CC0-1.0
Dedicated to the public domain under CC0 1.0 Universal.
-/
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases

/-!
# Both ends interior: the arithmetic of the coverage proof

Pure arithmetic about a box `U × V` with `V ≤ U` and the ends' bounding box
`[lx, hx] × [ly, hy]`.

* `XR U V lx hx`: what "no sep at a vertical cut at least two columns from
  both ends" says about `lx`, `hx`.
* `zc0`, `zr0`: the zoom quadrant (split `false`, `c` even) from the ends'
  extent `X`, `Y` in the corner frame.
* `ZC0`: the zoom's size conditions.
* `UC`: the U-turn's size conditions for the cut `c` and the row `ur`.
* `core`: under `XR` in both directions, the zoom's size conditions hold or
  the U-turn's hold for every cut within 3 below `c0`.

Reference: `provable/tcore_t.js` (same definitions).
-/

namespace StGilbert.Two

def ev (n : ℕ) : ℕ := n + n % 2
def cd3 (n : ℕ) : ℕ := (n + 2) / 3
def Sh (w h : ℕ) : Prop := 4 ≤ w ∧ 4 ≤ h ∧ w ≤ 3 * h ∧ h ≤ 3 * w

/-- No sep at a vertical cut `c` with `lx + 2 ≤ c ≤ hx - 1` and both parts
of aspect at most 3: at most one such cut, and if one, it fails parity. -/
def XR (U V lx hx : ℕ) : Prop :=
  (hx ≤ lx + 3 ∨ U < lx + cd3 V + 3 ∨ hx < cd3 V + 2 ∨ U < 2 * cd3 V + 1) ∧
  (max (lx + 2) (cd3 V) + 1 ≤ hx → max (lx + 2) (cd3 V) ≤ U - cd3 V →
    max (lx + 2) (cd3 V) % 2 = 1 ∧ V % 2 = 1 ∧ U % 2 = 0)

/-- Zoom quadrant width (split `false`): even. -/
def zc0 (V X Y : ℕ) : ℕ :=
  ev (max (max 4 (X + 2)) (max (cd3 (V - max 4 (Y + 2))) (cd3 (max 4 (Y + 2)))))

/-- Zoom quadrant height (split `false`). -/
def zr0 (V X Y : ℕ) : ℕ := max (max 4 (Y + 2)) (cd3 (zc0 V X Y))

def ZC0 (U V c r : ℕ) : Prop := c + 4 ≤ U ∧ r + 4 ≤ V ∧ Sh c r ∧ Sh (U - c) V ∧ Sh c (V - r)

/-- Least width of the right part of a U-turn. -/
def uwmin (V : ℕ) : ℕ := max 4 (cd3 (V - V / 2))

/-- U-turn row: the least row above `ly` with both right sub-parts of
aspect at most 3; even for an odd box (`o`). -/
def ur0 (V ly w : ℕ) : ℕ := max (ly + 1) (max 4 (max (cd3 w) (V - 3 * w)))
def ur (o : Bool) (V ly w : ℕ) : ℕ := if o then ev (ur0 V ly w) else ur0 V ly w

def UC (U V lx2 hy c r : ℕ) : Prop :=
  4 ≤ c ∧ Sh c V ∧ c ≤ lx2 ∧ r ≤ hy ∧ Sh (U - c) r ∧ Sh (U - c) (V - r)

/-! ## The zoom -/

theorem zc0_facts (V X Y : ℕ) :
    X + 2 ≤ zc0 V X Y ∧ 4 ≤ zc0 V X Y ∧ zc0 V X Y % 2 = 0 ∧
    (zc0 V X Y ≤ X + 3 ∨ zc0 V X Y ≤ max 4 (max (cd3 (V - max 4 (Y + 2))) (cd3 (max 4 (Y + 2)))) + 1) ∧
    cd3 (V - max 4 (Y + 2)) ≤ zc0 V X Y ∧ cd3 (max 4 (Y + 2)) ≤ zc0 V X Y := by
  unfold zc0 ev; omega

theorem zr0_facts (V X Y : ℕ) :
    max 4 (Y + 2) ≤ zr0 V X Y ∧ cd3 (zc0 V X Y) ≤ zr0 V X Y ∧
    (zr0 V X Y = max 4 (Y + 2) ∨ zr0 V X Y = cd3 (zc0 V X Y)) := by
  unfold zr0; omega

/-- The zoom's size conditions reduce to three. -/
theorem zc_of {U V X Y : ℕ} (hV : 20 ≤ V) (hUV : V ≤ U) (h9 : 4 * U ≤ 9 * V)
    (hW : zc0 V X Y + cd3 V ≤ U) (hH : zr0 V X Y + 4 ≤ V) (hT : zc0 V X Y ≤ 3 * (V - zr0 V X Y)) :
    ZC0 U V (zc0 V X Y) (zr0 V X Y) := by
  have hc := zc0_facts V X Y
  have hr := zr0_facts V X Y
  generalize zc0 V X Y = c at hc hr hW hT ⊢
  generalize zr0 V X Y = r at hr hH hT ⊢
  unfold ZC0 Sh
  unfold cd3 at hc hr hW
  omega

/-- No sep in x, in the zoom's frame (`lx = X - d`, `hx = X`, `lx + hx < U`):
the ends are close in x or both left of the band. -/
theorem xr_frame {U V X d : ℕ} (hV : 20 ≤ V) (hUV : V ≤ U) (hd : d ≤ X) (hXU : 2 * X + 1 ≤ U + d)
    (h : XR U V (X - d) X) : d ≤ 3 ∨ X ≤ cd3 V + 1 := by
  unfold XR cd3 at h; unfold cd3; omega

/-- The zoom is never too wide. -/
theorem zoom_noW {U V X d Y : ℕ} (hV : 20 ≤ V) (hUV : V ≤ U) (h9 : 4 * U ≤ 9 * V) (hd : d ≤ X)
    (hXU : 2 * X + 1 ≤ U + d) (hYV : Y < V) (h : XR U V (X - d) X) : zc0 V X Y + cd3 V ≤ U := by
  have hc := zc0_facts V X Y
  have hx := xr_frame hV hUV hd hXU h
  generalize zc0 V X Y = c at hc ⊢
  unfold XR at h
  unfold cd3 at h hx hc ⊢
  omega

/-- If the zoom fails, the ends span almost the whole height. -/
theorem zoom_YL {U V X d Y : ℕ} (hV : 20 ≤ V) (hUV : V ≤ U) (h9 : 4 * U ≤ 9 * V) (hd : d ≤ X)
    (hXU : 2 * X + 1 ≤ U + d) (hYV : Y < V) (h : XR U V (X - d) X)
    (hz : ¬ ZC0 U V (zc0 V X Y) (zr0 V X Y)) : 3 * V ≤ 3 * Y + zc0 V X Y + 5 ∨ V ≤ Y + 5 := by
  have hW := zoom_noW hV hUV h9 hd hXU hYV h
  have hc := zc0_facts V X Y
  have hr := zr0_facts V X Y
  have hx := xr_frame hV hUV hd hXU h
  have hn : ¬ (zr0 V X Y + 4 ≤ V ∧ zc0 V X Y ≤ 3 * (V - zr0 V X Y)) :=
    fun hh => hz (zc_of hV hUV h9 hW hh.1 hh.2)
  generalize zc0 V X Y = c at hc hr hW hn ⊢
  generalize zr0 V X Y = r at hr hn
  unfold cd3 at hc hr hW hx
  omega

theorem ur0_ge (V ly w : ℕ) :
    ly + 1 ≤ ur0 V ly w ∧ 4 ≤ ur0 V ly w ∧ cd3 w ≤ ur0 V ly w ∧ V - 3 * w ≤ ur0 V ly w :=
  ⟨le_max_left _ _, le_max_of_le_right (le_max_left _ _),
    le_max_of_le_right (le_max_of_le_right (le_max_left _ _)),
    le_max_of_le_right (le_max_of_le_right (le_max_right _ _))⟩

theorem ur0_cases (V ly w : ℕ) :
    ur0 V ly w = ly + 1 ∨ ur0 V ly w = 4 ∨ ur0 V ly w = cd3 w ∨ ur0 V ly w = V - 3 * w := by
  unfold ur0
  rcases max_cases (ly + 1) (max 4 (max (cd3 w) (V - 3 * w))) with h | h <;> rw [h.1]
  · exact Or.inl rfl
  · rcases max_cases 4 (max (cd3 w) (V - 3 * w)) with h' | h' <;> rw [h'.1]
    · exact Or.inr (Or.inl rfl)
    · rcases max_cases (cd3 w) (V - 3 * w) with h'' | h'' <;> rw [h''.1]
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))

theorem ur_facts (o : Bool) (V ly w : ℕ) :
    ly + 1 ≤ ur o V ly w ∧ 4 ≤ ur o V ly w ∧ cd3 w ≤ ur o V ly w ∧ V - 3 * w ≤ ur o V ly w ∧
    (ur o V ly w = ur0 V ly w ∨ ur o V ly w = ur0 V ly w + 1) ∧
    (o = false → ur o V ly w = ur0 V ly w) ∧ (o = true → ur o V ly w % 2 = 0) := by
  have h := ur0_ge V ly w
  rcases o with _ | _
  · have e : ur false V ly w = ur0 V ly w := rfl
    rw [e]
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, Or.inl rfl, fun _ => rfl, fun hh => absurd hh (by decide)⟩
  · have e : ur true V ly w = ur0 V ly w + ur0 V ly w % 2 := rfl
    rw [e]
    generalize ur0 V ly w = m at h
    refine ⟨by omega, by omega, by omega, by omega, by omega, fun hh => absurd hh (by decide),
      fun _ => by omega⟩

/-- U-turn row at most three times the right part's width. -/
theorem uG4 {V X Y ly c w ru ru0 : ℕ} (hV : 20 ≤ V) (hw1 : X + 1 ≤ w) (hw2 : cd3 (V - V / 2) ≤ w)
    (hw3 : 4 ≤ w) (hly : ly + Y + 1 ≤ V) (hl : 3 * V ≤ 3 * Y + c + 5 ∨ V ≤ Y + 5)
    (hc : c ≤ X + 3 ∨ c ≤ cd3 V + 2)
    (hru : ru = ru0 ∨ (ru = ru0 + 1 ∧ ru % 2 = 0 ∧ V % 2 = 1))
    (hru0 : ru0 = ly + 1 ∨ ru0 = 4 ∨ ru0 = cd3 w ∨ ru0 = V - 3 * w) : ru ≤ 3 * w := by
  unfold cd3 at hw2 hc hru0
  rcases hru0 with e | e | e | e <;> rcases hl with hl | hl <;> rcases hc with hc | hc <;> omega

/-- U-turn row at most the upper end's row. -/
theorem uG3 {U V X d Y ly hy c w wm ru ru0 : ℕ} (hV : 20 ≤ V) (hUV : V ≤ U) (h9 : 4 * U ≤ 9 * V)
    (hXU : 2 * X + 1 ≤ U + d) (hx : d ≤ 3 ∨ X ≤ cd3 V + 1)
    (hY1 : Y ≤ hy) (hly : ly + Y + 1 ≤ V) (hl : 3 * V ≤ 3 * Y + c + 5 ∨ V ≤ Y + 5)
    (hc1 : X + 2 ≤ c) (hc : c ≤ X + 3 ∨ c ≤ cd3 V + 2)
    (hwm : wm = 4 ∨ wm = cd3 (V - V / 2)) (hwm' : 4 ≤ wm ∧ cd3 (V - V / 2) ≤ wm)
    (hw1 : X + 1 ≤ w) (hw2 : wm ≤ w) (hw3 : w ≤ X + 4 ∨ w ≤ wm + 3)
    (hru : ru = ru0 ∨ (ru = ru0 + 1 ∧ ru % 2 = 0 ∧ V % 2 = 1))
    (hru0 : ru0 = ly + 1 ∨ ru0 = 4 ∨ ru0 = cd3 w ∨ ru0 = V - 3 * w) : ru ≤ hy := by
  unfold cd3 at hx hc hwm hwm' hru0
  by_cases hV28 : 28 ≤ V
  · rcases hru0 with e | e | e | e <;> rcases hl with hl | hl <;> rcases hc with hc | hc <;>
      rcases hx with hx | hx <;> rcases hw3 with hw3 | hw3 <;> omega
  · have hV' : V < 28 := by omega
    interval_cases V <;> rcases hru0 with e | e | e | e <;> rcases hl with hl | hl <;>
      rcases hc with hc | hc <;> rcases hx with hx | hx <;> rcases hw3 with hw3 | hw3 <;> omega

/-- The upper right part of the U-turn: height at least 4 and at least a third of the width. -/
theorem uG5 {U V X d Y ly hy c w wm ru ru0 : ℕ} (hV : 20 ≤ V) (hUV : V ≤ U) (h9 : 4 * U ≤ 9 * V)
    (hXU : 2 * X + 1 ≤ U + d) (hx : d ≤ 3 ∨ X ≤ cd3 V + 1)
    (hY1 : Y ≤ hy) (hhy : hy < V) (hly : ly + Y + 1 ≤ V) (hl : 3 * V ≤ 3 * Y + c + 5 ∨ V ≤ Y + 5)
    (hc1 : X + 2 ≤ c) (hc : c ≤ X + 3 ∨ c ≤ cd3 V + 2)
    (hwm : wm = 4 ∨ wm = cd3 (V - V / 2)) (hwm' : 4 ≤ wm ∧ cd3 (V - V / 2) ≤ wm)
    (hw1 : X + 1 ≤ w) (hw2 : wm ≤ w) (hw3 : w ≤ X + 4 ∨ w ≤ wm + 3)
    (hru : ru = ru0 ∨ (ru = ru0 + 1 ∧ ru % 2 = 0 ∧ V % 2 = 1))
    (hru0 : ru0 = ly + 1 ∨ ru0 = 4 ∨ ru0 = cd3 w ∨ ru0 = V - 3 * w) :
    4 ≤ V - ru ∧ w ≤ 3 * (V - ru) := by
  unfold cd3 at hx hc hwm hwm' hru0
  rcases hru0 with e | e | e | e <;> rcases hl with hl | hl <;> rcases hc with hc | hc <;>
    rcases hx with hx | hx <;> rcases hw3 with hw3 | hw3 <;> omega

/-- The U-turn's cut leaves a left part at least a third of the height. -/
theorem uG1 {U V X d ly hy Y c cu c0 wm : ℕ} (hV : 20 ≤ V) (hUV : V ≤ U) (h9 : 4 * U ≤ 9 * V)
    (hXU : 2 * X + 1 ≤ U + d) (hx : d ≤ 3 ∨ X ≤ cd3 V + 1)
    (hY4 : hy ≤ ly + 3 ∨ V < ly + cd3 U + 3 ∨ hy < cd3 U + 2 ∨ V < 2 * cd3 U + 1)
    (hY1 : Y ≤ hy) (hhy : hy < V) (hly : ly + Y + 1 ≤ V) (hYc : Y = hy ∨ Y = V - 1 - ly)
    (hl : 3 * V ≤ 3 * Y + c + 5 ∨ V ≤ Y + 5) (hc1 : X + 2 ≤ c) (hc : c ≤ X + 3 ∨ c ≤ cd3 V + 2)
    (hwm : wm = 4 ∨ wm = cd3 (V - V / 2)) (hwm' : 4 ≤ wm ∧ cd3 (V - V / 2) ≤ wm)
    (hc0 : c0 = U - 1 - X ∨ c0 = U - wm) (hc0' : c0 ≤ U - 1 - X ∧ c0 ≤ U - wm)
    (h1 : c0 ≤ cu + 3) : 4 ≤ cu ∧ V ≤ 3 * cu := by
  unfold cd3 at hx hY4 hc hwm hwm'
  rcases hl with hl | hl <;> rcases hc with hc | hc <;> rcases hx with hx | hx <;>
    rcases hc0 with e | e <;> omega

theorem uw_bounds {U X cu c0 wm : ℕ} (hXU : X < U) (hwU : wm ≤ U) (h1 : c0 ≤ cu + 3) (h2 : cu ≤ c0)
    (hc0 : c0 = U - 1 - X ∨ c0 = U - wm) (hc0' : c0 ≤ U - 1 - X ∧ c0 ≤ U - wm) :
    X + 1 ≤ U - cu ∧ wm ≤ U - cu ∧ (U - cu ≤ X + 4 ∨ U - cu ≤ wm + 3) ∧ cu ≤ U - 1 - X := by
  omega

theorem uc_assemble {U V X hy cu ru : ℕ} (hV : 4 ≤ V) (h9 : 4 * U ≤ 9 * V) (hcu : cu ≤ U - 1 - X)
    (hw : 4 ≤ U - cu) (hu2 : 4 ≤ ru) (hu3 : cd3 (U - cu) ≤ ru) (hu4 : V - 3 * (U - cu) ≤ ru)
    (g1 : 4 ≤ cu ∧ V ≤ 3 * cu) (g3 : ru ≤ hy) (g4 : ru ≤ 3 * (U - cu))
    (g5 : 4 ≤ V - ru ∧ U - cu ≤ 3 * (V - ru)) : UC U V (U - 1 - X) hy cu ru := by
  unfold UC Sh; unfold cd3 at hu3; omega

theorem uturn_core {U V X d ly hy c : ℕ} (o : Bool) (ho : o = true ↔ (U % 2 = 1 ∧ V % 2 = 1))
    (hV : 20 ≤ V) (hUV : V ≤ U) (h9 : 4 * U ≤ 9 * V) (hd : d ≤ X) (hXU : 2 * X + 1 ≤ U + d)
    (hly : ly ≤ hy) (hhy : hy < V) (hx : d ≤ 3 ∨ X ≤ cd3 V + 1) (hY : XR V U ly hy)
    (hc1 : X + 2 ≤ c) (hc2 : c ≤ X + 3 ∨ c ≤ cd3 V + 2)
    (hYL : 3 * V ≤ 3 * min hy (V - 1 - ly) + c + 5 ∨ V ≤ min hy (V - 1 - ly) + 5)
    (cu : ℕ) (h1 : min (U - 1 - X) (U - uwmin V) ≤ cu + 3) (h2 : cu ≤ min (U - 1 - X) (U - uwmin V)) :
    UC U V (U - 1 - X) hy cu (ur o V ly (U - cu)) := by
  have hXlt : X < U := by omega
  have hu := ur_facts o V ly (U - cu)
  have hu0 := ur0_cases V ly (U - cu)
  have hru : ur o V ly (U - cu) = ur0 V ly (U - cu) ∨
      (ur o V ly (U - cu) = ur0 V ly (U - cu) + 1 ∧ ur o V ly (U - cu) % 2 = 0 ∧ V % 2 = 1) := by
    rcases hu.2.2.2.2.1 with e | e
    · exact Or.inl e
    · cases o
      · exact Or.inl (hu.2.2.2.2.2.1 rfl)
      · exact Or.inr ⟨e, hu.2.2.2.2.2.2 rfl, (ho.1 rfl).2⟩
  obtain ⟨-, hu2, hu3, hu4, -, -, -⟩ := hu
  generalize ur o V ly (U - cu) = ru at hu2 hu3 hu4 hru ⊢
  generalize ur0 V ly (U - cu) = ru0 at hru hu0
  have hY4 := hY.1
  clear hY
  have hYm := min_le_left hy (V - 1 - ly)
  have hYm' := min_le_right hy (V - 1 - ly)
  have hYc : min hy (V - 1 - ly) = hy ∨ min hy (V - 1 - ly) = V - 1 - ly := by
    rcases min_cases hy (V - 1 - ly) with e | e <;> [left; right] <;> exact e.1
  generalize min hy (V - 1 - ly) = Y at hYm hYm' hYc hYL
  have hwm : max 4 (cd3 (V - V / 2)) = 4 ∨ max 4 (cd3 (V - V / 2)) = cd3 (V - V / 2) := by
    rcases max_cases 4 (cd3 (V - V / 2)) with e | e <;> [left; right] <;> exact e.1
  have hwm' : 4 ≤ max 4 (cd3 (V - V / 2)) ∧ cd3 (V - V / 2) ≤ max 4 (cd3 (V - V / 2)) :=
    ⟨le_max_left _ _, le_max_right _ _⟩
  have hwU : max 4 (cd3 (V - V / 2)) ≤ U := by
    rcases hwm with e | e <;> rw [e] <;> [omega; (unfold cd3; omega)]
  unfold uwmin at h1 h2
  generalize max 4 (cd3 (V - V / 2)) = wm at hwm hwm' hwU h1 h2
  have hc0 : min (U - 1 - X) (U - wm) = U - 1 - X ∨ min (U - 1 - X) (U - wm) = U - wm := by
    rcases min_cases (U - 1 - X) (U - wm) with e | e <;> [left; right] <;> exact e.1
  have hcc' : min (U - 1 - X) (U - wm) ≤ U - 1 - X ∧ min (U - 1 - X) (U - wm) ≤ U - wm :=
    ⟨min_le_left _ _, min_le_right _ _⟩
  generalize min (U - 1 - X) (U - wm) = c0 at hc0 hcc' h1 h2
  have hly' : ly + Y + 1 ≤ V := by clear hc0 hcc' h1 h2 hYL hc2 hx hY4 hru hu0; omega
  obtain ⟨hw1, hw2, hw3, hcu⟩ := uw_bounds hXlt hwU h1 h2 hc0 hcc'
  have g1 := uG1 hV hUV h9 hXU hx hY4 hYm hhy hly' hYc hYL hc1 hc2 hwm hwm' hc0 hcc' h1
  have g3 := uG3 hV hUV h9 hXU hx hYm hly' hYL hc1 hc2 hwm hwm' hw1 hw2 hw3 hru hu0
  have g4 := uG4 hV hw1 (le_trans hwm'.2 hw2) (le_trans hwm'.1 hw2) hly' hYL hc2 hru hu0
  have g5 := uG5 hV hUV h9 hXU hx hYm hhy hly' hYL hc1 hc2 hwm hwm' hw1 hw2 hw3 hru hu0
  exact uc_assemble (by omega) h9 hcu (le_trans hwm'.1 hw2) hu2 hu3 hu4 g1 g3 g4 g5

theorem zc0_le {V X Y : ℕ} (hV : 20 ≤ V) (hYV : Y < V) :
    zc0 V X Y ≤ X + 3 ∨ zc0 V X Y ≤ cd3 V + 2 := by
  have hc := (zc0_facts V X Y).2.2.2.1
  generalize zc0 V X Y = c at hc
  unfold cd3 at hc ⊢
  omega

/-- **The arithmetic core**: in the zoom's corner frame (`lx = X - d`,
`hx = X`), with no sep in either direction, the zoom's size conditions hold,
or the U-turn's hold for every cut within 3 below `c0`. -/
theorem core {U V X d ly hy : ℕ} (o : Bool) (ho : o = true ↔ (U % 2 = 1 ∧ V % 2 = 1))
    (hV : 20 ≤ V) (hUV : V ≤ U) (h9 : 4 * U ≤ 9 * V) (hd : d ≤ X) (hXU : 2 * X + 1 ≤ U + d)
    (hly : ly ≤ hy) (hhy : hy < V) (hX : XR U V (X - d) X) (hY : XR V U ly hy) :
    ZC0 U V (zc0 V X (min hy (V - 1 - ly))) (zr0 V X (min hy (V - 1 - ly))) ∨
    ∀ cu, min (U - 1 - X) (U - uwmin V) ≤ cu + 3 → cu ≤ min (U - 1 - X) (U - uwmin V) →
      UC U V (U - 1 - X) hy cu (ur o V ly (U - cu)) := by
  by_cases hz : ZC0 U V (zc0 V X (min hy (V - 1 - ly))) (zr0 V X (min hy (V - 1 - ly)))
  · exact Or.inl hz
  right
  intro cu h1 h2
  have hYV : min hy (V - 1 - ly) < V := lt_of_le_of_lt (min_le_left _ _) hhy
  exact uturn_core o ho hV hUV h9 hd hXU hly hhy (xr_frame hV hUV hd hXU hX) hY
    (zc0_facts V X _).1 (zc0_le hV hYV) (zoom_YL hV hUV h9 hd hXU hYV hX hz) cu h1 h2

end StGilbert.Two
