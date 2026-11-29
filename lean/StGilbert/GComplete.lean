/-
SPDX-License-Identifier: CC0-1.0
Dedicated to the public domain under CC0 1.0 Universal.
-/
import StGilbert.GLeafCheck

/-!
# Completeness of the general construction (in progress)

Goal: `gPath B a b` returns a path for every job with both sides at least 4,
aspect at most 3, distinct ends and compatible colours. This file holds the
finished parts.

* `leafG_some`: a one-path leaf job (`h ≤ w`, `gIsLeaf`) gets its stored path.
-/

namespace StGilbert

theorem compat_toO {B : Box} {a b : Cell} (ha : B.mem a) (hb : B.mem b) (hc : Compat B a b) :
    Compat ⟨0, 0, B.w, B.h⟩ (toO B a) (toO B b) := by
  unfold Box.mem at ha hb
  obtain ⟨h1, h2⟩ := hc
  refine ⟨fun hh => ?_, fun hh => ?_⟩
  · have := h1 hh; unfold col toO at *; dsimp only at *; omega
  · have := h2 hh; unfold col toO at *; dsimp only at *; omega

theorem toO_ne {B : Box} {a b : Cell} (ha : B.mem a) (hb : B.mem b) (hab : a ≠ b) :
    toO B a ≠ toO B b := by
  intro h
  apply hab
  unfold toO Box.mem at *
  simp only [Prod.mk.injEq] at h
  exact Prod.ext (by omega) (by omega)

/-- A one-path leaf job gets its stored path. -/
theorem leafG_some {B : Box} {a b : Cell} (hinv : InvG B a b) (hhw : B.h ≤ B.w) (hl : gIsLeaf B) :
    ∃ P, leafG B a b = some P := by
  obtain ⟨hw4, hh4, -, ha, hb, hab, hc⟩ := hinv
  have ha' := ha
  have hb' := hb
  unfold Box.mem at ha' hb'
  obtain ⟨P, hP, hcov⟩ := leafRel_cover hh4 hhw hl (by unfold toO; dsimp only; omega)
    (by unfold toO; dsimp only; omega) (toO_ne ha hb hab) (compat_toO ha hb hc)
  have hT := hcov.translate (B.x0, B.y0)
  simp only [List.map_cons, List.map_nil, tr_toO ha, tr_toO hb] at hT
  refine ⟨P.map (tr (B.x0, B.y0)), ?_⟩
  unfold leafG leafCandG
  rw [ite_eq_left hhw, hP]
  simp only [Option.map_some, Option.bind_some]
  rw [ite_eq_left (coverB_complete hT)]

end StGilbert
