/-
SPDX-License-Identifier: CC0-1.0
Dedicated to the public domain under CC0 1.0 Universal.
-/
import StGilbert.TwoTSound
import StGilbert.TwoTMain
import StGilbert.OneMain
import StGilbert.IPSCompute

/-!
# The st-Gilbert path for any two ends

`stgRules B s t`: the construction's rules. If an end is within distance 1
of a corner, the one-interior job (`onePath`, reversed if the end is `t`);
otherwise the T job (`Two.tCan`) on the box moved to the origin.

`stgPath B s t`: the rules' path, or, if the rules return nothing, a path
from the IPS path `ipsBox` (computable).

* `stgPath_spec`: for every box with both sides at least 4 and any two
  distinct colour-compatible cells, `stgPath` is a Hamiltonian path between
  them.
* `stgRules_sound`: a path the rules return is a Hamiltonian path.
* `stgRules_one`: on a box with sides at least 4 and aspect at most 3, the
  rules return a path when an end is within distance 1 of a corner.
* `stgRules_large`: on a box with sides at least 20 and aspect at most 9/4,
  the rules return a path for any two distinct colour-compatible ends; so
  there `stgPath` is the rules' path (`stgPath_rules`).

Not proved here: that the rules return a path on smaller or more elongated
boxes when both ends are farther than distance 1 from the corners, so
`stgPath` may use the IPS path `ipsBox` there. Runs and dilation: `RunsPath.lean`,
`DilPath.lean`, `StgMain.lean`.
-/

namespace StGilbert

open Two

/-- The construction's rules for any two ends. -/
def stgRules (B : Box) (s t : Cell) : Option (List Cell) :=
  if Inv1 B s t then some (stPath B s t)
  else if (nearK B s).isSome then onePath B s t
  else if (nearK B t).isSome then (onePath B t s).map List.reverse
  else (tCan B.w B.h (s.1 - B.x0, s.2 - B.y0) (t.1 - B.x0, t.2 - B.y0)).map (List.map (tr (B.x0, B.y0)))

theorem stgRules_sound {B : Box} {s t : Cell} {P : List Cell} (hs : B.mem s) (ht : B.mem t)
    (h : stgRules B s t = some P) : Cover B [(s, t)] [P] := by
  unfold stgRules at h
  split_ifs at h with hinv h1 h2
  · cases h; exact stPath_cover hinv
  · exact onePath_sound h
  · obtain ⟨P0, h0, rfl⟩ := Option.map_eq_some_iff.1 h
    exact (onePath_sound h0).reverse
  · obtain ⟨Q, hQ, rfl⟩ := Option.map_eq_some_iff.1 h
    have c0 := (tCan_sound hQ).translate (B.x0, B.y0)
    obtain ⟨x0, y0, w, hh⟩ := B
    obtain ⟨sx, sy⟩ := s
    obtain ⟨tx, ty⟩ := t
    simp only [Box.mem] at hs ht
    have e1 : tr (x0, y0) (sx - x0, sy - y0) = (sx, sy) := by
      simp only [tr, Prod.mk.injEq]; omega
    have e2 : tr (x0, y0) (tx - x0, ty - y0) = (tx, ty) := by
      simp only [tr, Prod.mk.injEq]; omega
    simpa only [List.map_cons, List.map_nil, e1, e2] using c0

theorem compat_symm {B : Box} {a b : Cell} (h : Compat B a b) : Compat B b a :=
  ⟨fun hh => ⟨(h.1 hh).2, (h.1 hh).1⟩, fun hh => Ne.symm (h.2 hh)⟩

/-- The rules give a path when an end is within distance 1 of a corner. -/
theorem stgRules_one {B : Box} {s t : Cell} (hsh : ShapeOK B) (hs : B.mem s) (ht : B.mem t)
    (hst : s ≠ t) (hc : Compat B s t) (hnear : (∃ k, NearC B k s) ∨ (∃ k, NearC B k t)) :
    (stgRules B s t).isSome := by
  unfold stgRules
  by_cases hinv : Inv1 B s t
  · simp [hinv]
  · simp only [hinv, ↓reduceIte]
    by_cases h1 : (nearK B s).isSome
    · simp only [h1, ↓reduceIte]
      obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 h1
      exact onePath_complete ⟨hsh, ht, Ne.symm hst, hc, ⟨k, nearK_spec hk⟩⟩
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      have hk : ∃ k, NearC B k t := by
        rcases hnear with ⟨k, hk⟩ | hk
        · exact absurd (Option.isSome_iff_exists.2 ⟨_, (nearK_complete ⟨k, hk⟩).choose_spec.1⟩) h1
        · exact hk
      obtain ⟨k, hk', -⟩ := nearK_complete hk
      have h2 : (nearK B t).isSome := by simp [hk']
      simp only [h2, ↓reduceIte, Option.isSome_map]
      exact onePath_complete ⟨hsh, hs, hst, compat_symm hc, hk⟩

/-- The st-Gilbert path: the rules' path, or the IPS path (`ipsBox`). -/
def stgPath (B : Box) (s t : Cell) : List Cell :=
  match stgRules B s t with
  | some P => P
  | none => ipsBox B s t

/-- **The st-Gilbert path is a Hamiltonian path**: on every box with both
sides at least 4, between any two distinct colour-compatible cells. -/
theorem stgPath_spec {B : Box} {s t : Cell} (hw : 4 ≤ B.w) (hh : 4 ≤ B.h) (hs : B.mem s)
    (ht : B.mem t) (hst : s ≠ t) (hc : Compat B s t) : Cover B [(s, t)] [stgPath B s t] := by
  unfold stgPath
  split
  · rename_i P hP
    exact stgRules_sound hs ht hP
  · exact ipsBox_cover hs ht hst (ipsAcc_of_compat hw hh hs ht hc)

/-- The rules give a path on boxes with sides at least 20 and aspect at
most 9/4. -/
theorem stgRules_large {B : Box} {s t : Cell} (hw : 20 ≤ B.w) (hh : 20 ≤ B.h)
    (h1 : 4 * B.w ≤ 9 * B.h) (h2 : 4 * B.h ≤ 9 * B.w) (hs : B.mem s) (ht : B.mem t) (hst : s ≠ t)
    (hc : Compat B s t) : (stgRules B s t).isSome := by
  by_cases hn : (∃ k, NearC B k s) ∨ (∃ k, NearC B k t)
  · exact stgRules_one ⟨by omega, by omega, by omega, by omega⟩ hs ht hst hc hn
  · simp only [not_or, not_exists] at hn
    have e1 : (nearK B s).isSome = false := by
      cases h : nearK B s with
      | none => rfl
      | some k => exact absurd (nearK_spec h) (hn.1 k)
    have e2 : (nearK B t).isSome = false := by
      cases h : nearK B t with
      | none => rfl
      | some k => exact absurd (nearK_spec h) (hn.2 k)
    have hinvn : ¬ Inv1 B s t := fun ⟨_, _, ka, _, _, ha, _⟩ => hn.1 ka ha
    unfold stgRules
    simp only [hinvn, e1, e2, Bool.false_eq_true, ↓reduceIte, Option.isSome_map]
    have hft := hn.2
    obtain ⟨x0, y0, w, h⟩ := B
    obtain ⟨sx, sy⟩ := s
    obtain ⟨tx, ty⟩ := t
    simp only [Box.mem] at hs ht hw hh h1 h2 ⊢
    have hne : ¬ (sx = tx ∧ sy = ty) := fun e => hst (by rw [e.1, e.2])
    refine tCan_complete hw hh h1 h2 (by simp only [boxO, Box.mem]; omega)
      (by simp only [boxO, Box.mem]; omega) (fun e => hne (by simp only [Prod.mk.injEq] at e; omega))
      ?_ ?_
    · unfold Compat at hc ⊢
      simp only [boxO, col] at hc ⊢
      obtain ⟨c1, c2⟩ := hc
      exact ⟨fun hh => by have := c1 hh; omega, fun hh => by have := c2 hh; omega⟩
    · intro k hk
      apply hft k
      obtain ⟨k1, k2⟩ := k
      unfold NearC at hk ⊢
      simp only [boxO, Box.mem] at hk ⊢
      cases k1 <;> cases k2 <;> simp only [Bool.cond_true, Bool.cond_false] at hk ⊢ <;> omega

/-- On boxes with sides at least 20 and aspect at most 9/4, `stgPath` is
the rules' path (no IPS fallback). -/
theorem stgPath_rules {B : Box} {s t : Cell} (hw : 20 ≤ B.w) (hh : 20 ≤ B.h)
    (h1 : 4 * B.w ≤ 9 * B.h) (h2 : 4 * B.h ≤ 9 * B.w) (hs : B.mem s) (ht : B.mem t) (hst : s ≠ t)
    (hc : Compat B s t) : stgRules B s t = some (stgPath B s t) := by
  obtain ⟨P, hP⟩ := Option.isSome_iff_exists.1 (stgRules_large hw hh h1 h2 hs ht hst hc)
  unfold stgPath
  rw [hP]

end StGilbert
