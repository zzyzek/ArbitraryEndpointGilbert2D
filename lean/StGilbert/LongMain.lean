/-
SPDX-License-Identifier: CC0-1.0
Dedicated to the public domain under CC0 1.0 Universal.
-/
import StGilbert.DilLong
import StGilbert.RunsLong
import StGilbert.LongCompleteU
import StGilbert.StgMain

/-!
# The st-Gilbert path on boxes of any aspect

`stgAll B s t`: the rules' path of `stgPath` when the long side is at most
9/4 times the short side, else the long-box path `longPath`.

`stgAll_main`: on every box with short side at least 20, for any two
distinct colour-compatible cells `s`, `t`, `stgAll B s t`

1. is a Hamiltonian path of the box from `s` to `t`;
2. has every straight run of at most 24 cells (at most 23 equal
   consecutive moves);
3. has dilation at most `94 + 197 · (1 + aspect)`: for every segment
   `S` with ends `x`, `y`, with `u` the short side and `w + h` the half
   perimeter, `u · |x − y|² ≤ (94 u + 197 (w + h)) · |S|` (squared
   Euclidean distance; `(w + h) / u` is one plus the aspect ratio).

Dilation has to grow with the aspect: in a box of width `u` and length `L`
the path has a segment whose ends are about `L` apart and which has about
`u · L` cells.

Not covered: boxes with short side below 20 and aspect above 9/4.
-/

namespace StGilbert.Long

/-- **Dilation of long-box paths**, in terms of the block size: with short
side `u`, `2 ≤ m`, and `60 m + 18 ≤ u`, every segment has
`m d2sq(x, y) ≤ (94 m + 2 (w + h)) |S|`. -/
theorem longPath_dil_m {B : Box} {s t : Cell} {P : List Cell} (h : longPath B s t = some P)
    {m : ℕ} (hm2 : 2 ≤ m) (hm : 60 * m + 18 ≤ min B.w B.h) :
    ∀ S, S <:+: P → ∀ x y, S.head? = some x → S.getLast? = some y →
      m * d2sq x y ≤ (94 * m + 2 * (B.w + B.h)) * S.length := by
  have hF := longPath_fat h hm2 hm
  obtain ⟨-, hch, hmem⟩ := cover1_facts (longPath_sound h)
  have hW : ∀ x ∈ P, ∀ y ∈ P, d1 x y ≤ B.w + B.h - 1 := fun x hx y hy => by
    have := d1_box (hmem x hx) (hmem y hy); omega
  have hwh : 1 ≤ B.w + B.h := by have := min_le_left B.w B.h; omega
  intro S hS x y hx hy
  have e := fatD_dil hF hch hW S hS x y hx hy
  have e2 : (2 * 45 + 4) * m + 2 * (B.w + B.h - 1 + 1) = 94 * m + 2 * (B.w + B.h) := by omega
  rw [e2] at e
  exact e

/-- A bound `k (w + h) |S|` with `k ≤ 197` is within the stated bound. -/
theorem dil_le_bound {k u W L : ℕ} (hk : k ≤ 197) : k * (W * L) ≤ (94 * u + 197 * W) * L := by
  calc k * (W * L) ≤ 197 * (W * L) := Nat.mul_le_mul_right _ hk
    _ ≤ 94 * u * L + 197 * (W * L) := Nat.le_add_left _ _
    _ = (94 * u + 197 * W) * L := by ring

/-- **Dilation of long-box paths** (Euclidean): with `u` the short side,
`u · d2sq(x, y) ≤ (94 u + 197 (w + h)) · |S|` for every segment `S` with
ends `x`, `y`. -/
theorem longPath_dil {B : Box} {s t : Cell} {P : List Cell} (h : longPath B s t = some P) :
    ∀ S, S <:+: P → ∀ x y, S.head? = some x → S.getLast? = some y →
      min B.w B.h * d2sq x y ≤ (94 * min B.w B.h + 197 * (B.w + B.h)) * S.length := by
  intro S hS x y hx hy
  obtain ⟨-, hch, hmem⟩ := cover1_facts (longPath_sound h)
  have hxP : x ∈ P := hS.subset (List.mem_of_mem_head? hx)
  have hyP : y ∈ P := hS.subset (List.mem_of_getLast? hy)
  have hd : d1 x y + 1 ≤ B.w + B.h := d1_box (hmem x hxP) (hmem y hyP)
  have hlen : d1 x y + 1 ≤ S.length := chain_d1 (hch.infix hS) hx hy
  by_cases hsm : min B.w B.h < 138
  · -- small width: the segment is at least as long as the distance of its ends
    have h1 : d2sq x y ≤ (B.w + B.h) * S.length := by
      calc d2sq x y ≤ d1 x y ^ 2 := d2sq_le_d1_sq x y
        _ = d1 x y * d1 x y := by ring
        _ ≤ (B.w + B.h) * S.length := Nat.mul_le_mul (by omega) (by omega)
    calc min B.w B.h * d2sq x y ≤ 137 * ((B.w + B.h) * S.length) := Nat.mul_le_mul (by omega) h1
      _ ≤ (94 * min B.w B.h + 197 * (B.w + B.h)) * S.length := dil_le_bound (by norm_num)
  · -- blocks dense for `m = (u - 18) / 60 ≥ 2`
    have hm2 : 2 ≤ (min B.w B.h - 18) / 60 := by omega
    have hm : 60 * ((min B.w B.h - 18) / 60) + 18 ≤ min B.w B.h := by omega
    have key := longPath_dil_m h hm2 hm S hS x y hx hy
    generalize hmd : (min B.w B.h - 18) / 60 = m at hm2 hm key
    generalize min B.w B.h = u at hm2 hm key hsm hmd ⊢
    have hum : 2 * u ≤ 197 * m := by omega
    have hmain : m * (u * d2sq x y) ≤ m * ((94 * u + 197 * (B.w + B.h)) * S.length) := by
      calc m * (u * d2sq x y) = u * (m * d2sq x y) := by ring
        _ ≤ u * ((94 * m + 2 * (B.w + B.h)) * S.length) := Nat.mul_le_mul_left _ key
        _ = m * (94 * u * S.length) + 2 * u * ((B.w + B.h) * S.length) := by ring
        _ ≤ m * (94 * u * S.length) + 197 * m * ((B.w + B.h) * S.length) :=
          Nat.add_le_add_left (Nat.mul_le_mul_right _ hum) _
        _ = m * ((94 * u + 197 * (B.w + B.h)) * S.length) := by ring
    exact Nat.le_of_mul_le_mul_left hmain (by omega)

/-- From the `d2sq` form of the dilation bound to integer coordinates. -/
theorem dil_of_d2sq {u W L : ℕ} {x y : Cell} (h : u * d2sq x y ≤ (94 * u + 197 * W) * L) :
    (u : ℤ) * (((x.1 : ℤ) - y.1) ^ 2 + ((x.2 : ℤ) - y.2) ^ 2) ≤
      (94 * (u : ℤ) + 197 * (W : ℤ)) * L := by
  rw [← d2sq_eq_euclid]
  exact_mod_cast h

/-- From the L1 form of the dilation bound to squared Euclidean distance. -/
theorem dil_of_d1 {u W L : ℕ} {x y : Cell} (h : u * d1 x y ^ 2 ≤ (94 * u + 197 * W) * L) :
    (u : ℤ) * (((x.1 : ℤ) - y.1) ^ 2 + ((x.2 : ℤ) - y.2) ^ 2) ≤
      (94 * (u : ℤ) + 197 * (W : ℤ)) * L :=
  dil_of_d2sq ((Nat.mul_le_mul_left u (d2sq_le_d1_sq x y)).trans h)

/-- From a constant bound `56` on squared Euclidean distance to the bound with
the aspect term. -/
theorem dil_of_const {u W L : ℕ} {E : ℤ} (h : E ≤ 56 * (L : ℤ)) :
    (u : ℤ) * E ≤ (94 * (u : ℤ) + 197 * (W : ℤ)) * L := by
  have hu0 : (0 : ℤ) ≤ u := by positivity
  have hW0 : (0 : ℤ) ≤ W := by positivity
  have hL0 : (0 : ℤ) ≤ L := by positivity
  calc (u : ℤ) * E ≤ (u : ℤ) * (56 * L) := mul_le_mul_of_nonneg_left h hu0
    _ ≤ (94 * (u : ℤ) + 197 * (W : ℤ)) * L := by nlinarith

end StGilbert.Long

namespace StGilbert

open Long

/-- The st-Gilbert path on any box: the rules' path when the long side is
at most 9/4 times the short side, the long-box path otherwise. -/
def stgAll (B : Box) (s t : Cell) : List Cell :=
  if 4 * B.w ≤ 9 * B.h ∧ 4 * B.h ≤ 9 * B.w then stgPath B s t else (longPath B s t).getD []

/-- **The st-Gilbert path on boxes of any aspect** with short side at least
20, between any two distinct colour-compatible cells: a Hamiltonian path;
every straight run has at most 24 cells; every segment `S` with ends `x`,
`y` has `u · |x − y|² ≤ (94 u + 197 (w + h)) · |S|`, with `u` the short
side (squared Euclidean distance). -/
theorem stgAll_main {B : Box} {s t : Cell} (hw : 20 ≤ B.w) (hh : 20 ≤ B.h) (hs : B.mem s)
    (ht : B.mem t) (hst : s ≠ t) (hc : Compat B s t) :
    Cover B [(s, t)] [stgAll B s t] ∧ RunLE 23 (dirs (stgAll B s t)) ∧
      ∀ S, S <:+: stgAll B s t → ∀ x y, S.head? = some x → S.getLast? = some y →
        ((min B.w B.h : ℕ) : ℤ) * (((x.1 : ℤ) - y.1) ^ 2 + ((x.2 : ℤ) - y.2) ^ 2) ≤
          (94 * ((min B.w B.h : ℕ) : ℤ) + 197 * ((B.w + B.h : ℕ) : ℤ)) * S.length := by
  unfold stgAll
  split_ifs with ha
  · obtain ⟨c, -, d⟩ := stgPath_main (by omega) (by omega) ha.1 ha.2 hs ht hst hc
    exact ⟨c, (stgPath_runs hw hh ha.1 ha.2 hs ht hst hc).mono (by norm_num),
      fun S hS x y hx hy => dil_of_const (d S hS x y hx hy)⟩
  · have hV : 9 * min B.w B.h < 4 * max B.w B.h := by omega
    have hsome := longPath_complete (by omega) hV hs ht hst hc
    obtain ⟨P, hP⟩ := Option.isSome_iff_exists.1 hsome
    rw [hP]
    simp only [Option.getD_some]
    exact ⟨longPath_sound hP, longPath_runs hP,
      fun S hS x y hx hy => dil_of_d2sq (longPath_dil hP S hS x y hx hy)⟩

end StGilbert
