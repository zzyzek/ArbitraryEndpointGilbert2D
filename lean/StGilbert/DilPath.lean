/-
SPDX-License-Identifier: CC0-1.0
Dedicated to the public domain under CC0 1.0 Universal.
-/
import StGilbert.DilTwo
import StGilbert.Path

/-!
# Dilation of the st-Gilbert path (Euclidean)

* `stgRules_dil`: on boxes with aspect at most 9/4, every segment `S` of a
  path `stgRules` returns has `d2sq(x, y) ≤ 56 · |S|`.
* `stgPath_dil`: the same for `stgPath` on boxes with sides at least 20 and
  aspect at most 9/4.
* `stgPath_dil_euclid`: the same stated directly in integer coordinates
  `((x.1 : ℤ) - y.1)² + ((x.2 : ℤ) - y.2)² ≤ 56 · |S|`.

Where `stgPath` uses the IPS path `ipsBox` (boxes with a side below 20),
dilation is bounded by the box diameter (`≤ 45 ≤ 56`, `stgPath_dil_all` in
`StgMain.lean`).
-/

namespace StGilbert

open Two

/-- **Dilation of the rules' paths** (Euclidean, aspect at most 9/4). -/
theorem stgRules_dil {B : Box} {s t : Cell} {P : List Cell}
    (h1 : 4 * B.w ≤ 9 * B.h) (h2 : 4 * B.h ≤ 9 * B.w)
    (h : stgRules B s t = some P) : SegB 56 P := by
  unfold stgRules at h
  split_ifs at h with hinv ho1 ho2
  · cases h; exact (stPath_dil hinv).segB.mono (by norm_num)
  · exact (onePath_dil h).2.mono (by norm_num)
  · obtain ⟨P0, h0, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ((onePath_dil h0).2.reverse).mono (by norm_num)
  · obtain ⟨Q, hQ, rfl⟩ := Option.map_eq_some_iff.1 h
    exact (tCan_dil h1 h2 hQ).map fun x _ y _ => d2sq_tr _ x y

/-- **Dilation of the st-Gilbert path** (Euclidean) on boxes with sides at least
20 and aspect at most 9/4. -/
theorem stgPath_dil {B : Box} {s t : Cell} (hw : 20 ≤ B.w) (hh : 20 ≤ B.h)
    (h1 : 4 * B.w ≤ 9 * B.h) (h2 : 4 * B.h ≤ 9 * B.w) (hs : B.mem s) (ht : B.mem t) (hst : s ≠ t)
    (hc : Compat B s t) : SegB 56 (stgPath B s t) :=
  stgRules_dil h1 h2 (stgPath_rules hw hh h1 h2 hs ht hst hc)

/-- The squared Euclidean distance of two cells is at most their squared L1
distance. -/
theorem euclid_le_d1 (x y : Cell) :
    ((x.1 : ℤ) - y.1) ^ 2 + ((x.2 : ℤ) - y.2) ^ 2 ≤ ((d1 x y : ℕ) : ℤ) ^ 2 := by
  rw [← d2sq_eq_euclid]
  exact_mod_cast d2sq_le_d1_sq x y

/-- **Dilation of the st-Gilbert path** (Euclidean) on boxes with sides at
least 20 and aspect at most 9/4: for every segment `S` of the path with ends
`x`, `y`, the squared Euclidean distance of `x` and `y` is at most `56`
times the number of cells of `S`. -/
theorem stgPath_dil_euclid {B : Box} {s t : Cell} (hw : 20 ≤ B.w) (hh : 20 ≤ B.h)
    (h1 : 4 * B.w ≤ 9 * B.h) (h2 : 4 * B.h ≤ 9 * B.w) (hs : B.mem s) (ht : B.mem t) (hst : s ≠ t)
    (hc : Compat B s t) {S : List Cell} (hS : S <:+: stgPath B s t) {x y : Cell}
    (hx : S.head? = some x) (hy : S.getLast? = some y) :
    ((x.1 : ℤ) - y.1) ^ 2 + ((x.2 : ℤ) - y.2) ^ 2 ≤ 56 * S.length := by
  have h := stgPath_dil hw hh h1 h2 hs ht hst hc S hS x y hx hy
  rw [← d2sq_eq_euclid]
  exact_mod_cast h

end StGilbert
