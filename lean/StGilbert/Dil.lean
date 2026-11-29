/-
SPDX-License-Identifier: CC0-1.0
Dedicated to the public domain under CC0 1.0 Universal.
-/
import StGilbert.Runs
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-!
# Dilation of the corner construction (Euclidean)

`d2sq p q = dx p q ^ 2 + dy p q ^ 2` is the squared Euclidean distance of two
cells. A segment `S` satisfies `SegLE C S` when `d2sq (head) (last) ≤ C · |S|`.

`DilInv P`: every prefix and every suffix of `P` satisfies `SegLE 15`, every
segment `SegLE 32`.

* Leaves (`h ≤ w ≤ 11`): squared diameter at most `10² + 10² = 200 ≤ 15²`,
  giving `SegLE 15` directly via `d2sq ≤ diam · |S|`.
* `case1`, `case2a`: each half covers at least `1/3` of the box (`d2sq ≤ 10 |half| ≤ 15 |S|`).
* `case3`: box aspect `≤ 3/2` (`6 (w² + h²) ≤ 13 w h`), corner pieces at least
  `1/6` of the box (`d2sq ≤ 13 |P1| ≤ 15 |S|`), middle piece at least `1/2`.
* `case2b` non-leaf: corner pieces at least `1/6` of the box (`d2sq ≤ 20 |P1|`),
  closed at `15` by `num_box_corner` (combining box diameter with 2D vector
  Cauchy–Schwarz); middle piece `R` at least `1/2` of the box.
* `case2b` leaf strip (`cs ≤ 11, h ≤ 11`, 211 instances): prefix/suffix bound
  `15` verified by `decide +kernel`; segment bound `32` proved algebraically.

Main theorems: `stPath_dil`, `stPath_dil_euclid` (`|x − y|² ≤ 32 · |S|`).
-/

namespace StGilbert

/-! ## Distances -/

/-- Horizontal distance of two cells. -/
def dx (p q : Cell) : ℕ := (p.1 - q.1) + (q.1 - p.1)

/-- Vertical distance of two cells. -/
def dy (p q : Cell) : ℕ := (p.2 - q.2) + (q.2 - p.2)

/-- L1 distance of two cells. -/
def d1 (p q : Cell) : ℕ := dx p q + dy p q

/-- Squared Euclidean distance of two cells. -/
def d2sq (p q : Cell) : ℕ := dx p q ^ 2 + dy p q ^ 2

theorem dx_comm (p q : Cell) : dx p q = dx q p := by unfold dx; omega
theorem dy_comm (p q : Cell) : dy p q = dy q p := by unfold dy; omega
theorem d1_comm (p q : Cell) : d1 p q = d1 q p := by unfold d1; rw [dx_comm, dy_comm]
theorem d2sq_comm (p q : Cell) : d2sq p q = d2sq q p := by unfold d2sq; rw [dx_comm, dy_comm]

theorem dx_tri (p q r : Cell) : dx p r ≤ dx p q + dx q r := by unfold dx; omega
theorem dy_tri (p q r : Cell) : dy p r ≤ dy p q + dy q r := by unfold dy; omega
theorem d1_tri (p q r : Cell) : d1 p r ≤ d1 p q + d1 q r := by unfold d1 dx dy; omega

theorem d1_adj {p q : Cell} (h : Adj p q) : d1 p q = 1 := by unfold d1 dx dy Adj at *; omega

theorem d2sq_adj {p q : Cell} (h : Adj p q) : d2sq p q = 1 := by
  have h1 := d1_adj h
  unfold d1 at h1
  unfold d2sq
  rcases (by omega : dx p q = 1 ∧ dy p q = 0 ∨ dx p q = 0 ∧ dy p q = 1) with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
    simp [hx, hy]

theorem d2sq_le_d1_sq (p q : Cell) : d2sq p q ≤ d1 p q ^ 2 := by
  unfold d2sq d1
  calc dx p q ^ 2 + dy p q ^ 2 ≤ dx p q ^ 2 + 2 * dx p q * dy p q + dy p q ^ 2 := by omega
    _ = (dx p q + dy p q) ^ 2 := by ring

theorem d2sq_eq_euclid (x y : Cell) :
    ((d2sq x y : ℕ) : ℤ) = ((x.1 : ℤ) - y.1) ^ 2 + ((x.2 : ℤ) - y.2) ^ 2 := by
  unfold d2sq dx dy
  push_cast
  have h1 : (((x.1 - y.1 : ℕ) : ℤ) + ((y.1 - x.1 : ℕ) : ℤ)) ^ 2 = ((x.1 : ℤ) - y.1) ^ 2 := by
    by_cases h : x.1 ≤ y.1
    · have e1 : ((x.1 - y.1 : ℕ) : ℤ) = 0 := by omega
      have e2 : ((y.1 - x.1 : ℕ) : ℤ) = (y.1 : ℤ) - x.1 := by omega
      rw [e1, e2]; ring
    · have e1 : ((x.1 - y.1 : ℕ) : ℤ) = (x.1 : ℤ) - y.1 := by omega
      have e2 : ((y.1 - x.1 : ℕ) : ℤ) = 0 := by omega
      rw [e1, e2]; ring
  have h2 : (((x.2 - y.2 : ℕ) : ℤ) + ((y.2 - x.2 : ℕ) : ℤ)) ^ 2 = ((x.2 : ℤ) - y.2) ^ 2 := by
    by_cases h : x.2 ≤ y.2
    · have e1 : ((x.2 - y.2 : ℕ) : ℤ) = 0 := by omega
      have e2 : ((y.2 - x.2 : ℕ) : ℤ) = (y.2 : ℤ) - x.2 := by omega
      rw [e1, e2]; ring
    · have e1 : ((x.2 - y.2 : ℕ) : ℤ) = (x.2 : ℤ) - y.2 := by omega
      have e2 : ((y.2 - x.2 : ℕ) : ℤ) = 0 := by omega
      rw [e1, e2]; ring
  rw [h1, h2]

theorem d2sq_swap (x y : Cell) : d2sq x.swap y.swap = d2sq x y := by
  unfold d2sq dx dy; simp only [Prod.fst_swap, Prod.snd_swap]; ring

theorem d2sq_tr (o x y : Cell) : d2sq (tr o x) (tr o y) = d2sq x y := by
  unfold d2sq dx dy tr; simp only
  have e1 : x.1 + o.1 - (y.1 + o.1) + (y.1 + o.1 - (x.1 + o.1)) = x.1 - y.1 + (y.1 - x.1) := by omega
  have e2 : x.2 + o.2 - (y.2 + o.2) + (y.2 + o.2 - (x.2 + o.2)) = x.2 - y.2 + (y.2 - x.2) := by omega
  rw [e1, e2]

theorem d1_refl {B : Box} {x y : Cell} (hx : B.mem x) (hy : B.mem y) :
    d1 (B.refl x) (B.refl y) = d1 x y := by
  unfold Box.mem at hx hy; unfold d1 dx dy Box.refl; dsimp only; omega

theorem d1_reflY {B : Box} {x y : Cell} (hx : B.mem x) (hy : B.mem y) :
    d1 (B.reflY x) (B.reflY y) = d1 x y := by
  unfold Box.mem at hx hy; unfold d1 dx dy Box.reflY; dsimp only; omega

theorem d2sq_refl {B : Box} {x y : Cell} (hx : B.mem x) (hy : B.mem y) :
    d2sq (B.refl x) (B.refl y) = d2sq x y := by
  unfold Box.mem at hx hy; unfold d2sq dx dy Box.refl; dsimp only
  have e : 2 * B.x0 + B.w - (x.1 + 1) - (2 * B.x0 + B.w - (y.1 + 1)) +
      (2 * B.x0 + B.w - (y.1 + 1) - (2 * B.x0 + B.w - (x.1 + 1))) =
      x.1 - y.1 + (y.1 - x.1) := by omega
  rw [e]

theorem d2sq_reflY {B : Box} {x y : Cell} (hx : B.mem x) (hy : B.mem y) :
    d2sq (B.reflY x) (B.reflY y) = d2sq x y := by
  unfold Box.mem at hx hy; unfold d2sq dx dy Box.reflY; dsimp only
  have e : 2 * B.y0 + B.h - (x.2 + 1) - (2 * B.y0 + B.h - (y.2 + 1)) +
      (2 * B.y0 + B.h - (y.2 + 1) - (2 * B.y0 + B.h - (x.2 + 1))) =
      x.2 - y.2 + (y.2 - x.2) := by omega
  rw [e]

/-! ## Predicates -/

/-- The ends of `S` are at squared Euclidean distance at most `C` times its length. -/
def SegLE (C : ℕ) (S : List Cell) : Prop :=
  ∀ x y, S.head? = some x → S.getLast? = some y → d2sq x y ≤ C * S.length

/-- Corner dilation invariant: prefixes and suffixes `≤ 15`, segments `≤ 32`. -/
def DilInv (P : List Cell) : Prop :=
  (∀ S, S <+: P → SegLE 15 S) ∧ (∀ S, S <:+ P → SegLE 15 S) ∧ (∀ S, S <:+: P → SegLE 32 S)

/-- Rational Euclidean fatness: `q · d2sq x y ≤ p · |P|` for all `x, y ∈ P`. -/
def Diam2LE (p q : ℕ) (P : List Cell) : Prop :=
  ∀ x ∈ P, ∀ y ∈ P, q * d2sq x y ≤ p * P.length

/-! ## Box geometry and basic inequalities -/

theorem d1_box {B : Box} {x y : Cell} (hx : B.mem x) (hy : B.mem y) :
    d1 x y + 1 ≤ B.w + B.h := by
  unfold Box.mem at hx hy; unfold d1 dx dy; omega

theorem d2sq_box {B : Box} {x y : Cell} (hx : B.mem x) (hy : B.mem y) :
    d2sq x y ≤ (B.w - 1) ^ 2 + (B.h - 1) ^ 2 := by
  unfold Box.mem at hx hy
  have h1 : dx x y ≤ B.w - 1 := by unfold dx; omega
  have h2 : dy x y ≤ B.h - 1 := by unfold dy; omega
  unfold d2sq
  exact Nat.add_le_add (Nat.pow_le_pow_left h1 2) (Nat.pow_le_pow_left h2 2)

theorem d2sq_box_wh {B : Box} {x y : Cell} (hx : B.mem x) (hy : B.mem y) :
    d2sq x y ≤ B.w ^ 2 + B.h ^ 2 :=
  (d2sq_box hx hy).trans (Nat.add_le_add (Nat.pow_le_pow_left (by omega) 2)
    (Nat.pow_le_pow_left (by omega) 2))

theorem euclid_sq_le_ten_thirds {w h : ℕ} (h1 : w ≤ 3 * h) (h2 : h ≤ 3 * w) :
    3 * (w ^ 2 + h ^ 2) ≤ 10 * (w * h) := by
  have : (3 : ℤ) * ((w : ℤ) ^ 2 + h ^ 2) ≤ 10 * ((w : ℤ) * h) := by
    have a1 : (0 : ℤ) ≤ 3 * h - w := by omega
    have a2 : (0 : ℤ) ≤ 3 * w - h := by omega
    nlinarith [mul_nonneg a1 a2]
  exact_mod_cast this

theorem euclid_sq_le_13_6 {w h : ℕ} (h1 : 2 * w ≤ 3 * h) (h2 : 2 * h ≤ 3 * w) :
    6 * (w ^ 2 + h ^ 2) ≤ 13 * (w * h) := by
  have : (6 : ℤ) * ((w : ℤ) ^ 2 + h ^ 2) ≤ 13 * ((w : ℤ) * h) := by
    have a1 : (0 : ℤ) ≤ 3 * h - 2 * w := by omega
    have a2 : (0 : ℤ) ≤ 3 * w - 2 * h := by omega
    nlinarith [mul_nonneg a1 a2]
  exact_mod_cast this

theorem euclid_sq_le_97_36 {w h : ℕ} (h1 : 4 * w ≤ 9 * h) (h2 : 4 * h ≤ 9 * w) :
    36 * (w ^ 2 + h ^ 2) ≤ 97 * (w * h) := by
  have : (36 : ℤ) * ((w : ℤ) ^ 2 + h ^ 2) ≤ 97 * ((w : ℤ) * h) := by
    have a1 : (0 : ℤ) ≤ 9 * h - 4 * w := by omega
    have a2 : (0 : ℤ) ≤ 9 * w - 4 * h := by omega
    nlinarith [mul_nonneg a1 a2]
  exact_mod_cast this

theorem chain_d1 : ∀ {S : List Cell} {x y : Cell}, S.IsChain Adj → S.head? = some x →
    S.getLast? = some y → d1 x y + 1 ≤ S.length
  | [], _, _, _, hx, _ => by simp at hx
  | [z], x, y, _, hx, hy => by
    simp only [List.head?_cons, Option.some.injEq, List.getLast?_singleton] at hx hy
    subst hx; subst hy; unfold d1 dx dy; simp
  | z :: w :: l, x, y, hc, hx, hy => by
    simp only [List.head?_cons, Option.some.injEq] at hx
    subst hx
    rw [List.getLast?_cons_cons] at hy
    obtain ⟨hzw, hc'⟩ := List.isChain_cons_cons.1 hc
    have := chain_d1 (x := w) hc' rfl hy
    have := d1_tri z w y
    rw [d1_adj hzw] at this
    simp only [List.length_cons] at *
    omega

theorem chain_d2sq {S : List Cell} {x y : Cell} (hc : S.IsChain Adj) (hx : S.head? = some x)
    (hy : S.getLast? = some y) : d2sq x y ≤ (S.length - 1) ^ 2 := by
  have h1 := chain_d1 hc hx hy
  exact (d2sq_le_d1_sq x y).trans (Nat.pow_le_pow_left (by omega) 2)

/-- If every cell of a chain `S` lies in a box whose squared Euclidean diameter
is at most `K²`, then `d2sq x y ≤ K · |S|`. -/
theorem seg_box_euclid {S : List Cell} {B : Box} {K : ℕ} (hc : S.IsChain Adj)
    (hB : ∀ p ∈ S, B.mem p) (hK : (B.w - 1) ^ 2 + (B.h - 1) ^ 2 ≤ K ^ 2) : SegLE K S := by
  intro x y hx hy
  have h1 : d2sq x y ≤ K ^ 2 :=
    (d2sq_box (hB x (List.mem_of_mem_head? hx)) (hB y (List.mem_of_getLast? hy))).trans hK
  have h2 : d2sq x y ≤ S.length ^ 2 :=
    (chain_d2sq hc hx hy).trans (Nat.pow_le_pow_left (by omega) 2)
  have h3 : d2sq x y ^ 2 ≤ (K * S.length) ^ 2 := by
    calc d2sq x y ^ 2 = d2sq x y * d2sq x y := by ring
      _ ≤ K ^ 2 * S.length ^ 2 := Nat.mul_le_mul h1 h2
      _ = (K * S.length) ^ 2 := by ring
  exact (Nat.pow_le_pow_iff_left (by norm_num)).1 h3

/-! ## 2D vector Cauchy–Schwarz and junction arithmetic -/

/-- 2D vector Cauchy–Schwarz: squared Euclidean norms add their constants. -/
theorem cs2_vec {ax ay bx by' A B m n : ℕ}
    (ha : ax ^ 2 + ay ^ 2 ≤ A * m) (hb : bx ^ 2 + by' ^ 2 ≤ B * n) :
    (ax + bx) ^ 2 + (ay + by') ^ 2 ≤ (A + B) * (m + n) := by
  have hcross : (ax * bx + ay * by') ^ 2 ≤ (A * n) * (B * m) := by
    have h1 : ((ax : ℤ) * bx + ay * by') ^ 2 ≤ ((ax : ℤ) ^ 2 + ay ^ 2) * ((bx : ℤ) ^ 2 + by' ^ 2) := by
      nlinarith [sq_nonneg ((ax : ℤ) * by' - ay * bx)]
    have h1' : (ax * bx + ay * by') ^ 2 ≤ (ax ^ 2 + ay ^ 2) * (bx ^ 2 + by' ^ 2) := by
      exact_mod_cast h1
    calc (ax * bx + ay * by') ^ 2 ≤ (ax ^ 2 + ay ^ 2) * (bx ^ 2 + by' ^ 2) := h1'
      _ ≤ (A * m) * (B * n) := Nat.mul_le_mul ha hb
      _ = (A * n) * (B * m) := by ring
  have h2 : (2 * (ax * bx + ay * by')) ^ 2 ≤ (A * n + B * m) ^ 2 := by
    have : ((2 * (ax * bx + ay * by') : ℕ) : ℤ) ^ 2 ≤ ((A * n + B * m : ℕ) : ℤ) ^ 2 := by
      push_cast
      have hc : ((ax : ℤ) * bx + ay * by') ^ 2 ≤ ((A : ℤ) * n) * ((B : ℤ) * m) := by
        exact_mod_cast hcross
      nlinarith [sq_nonneg ((A : ℤ) * n - B * m)]
    exact_mod_cast this
  have h3 : 2 * (ax * bx + ay * by') ≤ A * n + B * m := (Nat.pow_le_pow_iff_left (by norm_num)).1 h2
  nlinarith

/-- One adjacent move on top of a bounded vector sum adds only `+ 2` to the constant. -/
theorem join1_vec {Xx Xy ux uy T L D : ℕ} (hX : Xx ^ 2 + Xy ^ 2 ≤ T * L)
    (hu : ux ^ 2 + uy ^ 2 ≤ 1) (htriv : (Xx + ux) ^ 2 + (Xy + uy) ^ 2 ≤ (L - 1) ^ 2)
    (hD : T + 2 ≤ D) : (Xx + ux) ^ 2 + (Xy + uy) ^ 2 ≤ D * L := by
  by_cases hsm : L ≤ D + 1
  · calc (Xx + ux) ^ 2 + (Xy + uy) ^ 2 ≤ (L - 1) ^ 2 := htriv
      _ = (L - 1) * (L - 1) := by ring
      _ ≤ D * L := Nat.mul_le_mul (by omega) (by omega)
  · have hL : T + 4 ≤ L := by omega
    have hdot : (Xx * ux + Xy * uy) ^ 2 ≤ T * L := by
      have h1 : ((Xx : ℤ) * ux + Xy * uy) ^ 2 ≤ ((Xx : ℤ) ^ 2 + Xy ^ 2) * ((ux : ℤ) ^ 2 + uy ^ 2) := by
        nlinarith [sq_nonneg ((Xx : ℤ) * uy - Xy * ux)]
      have h1' : (Xx * ux + Xy * uy) ^ 2 ≤ (Xx ^ 2 + Xy ^ 2) * (ux ^ 2 + uy ^ 2) := by
        exact_mod_cast h1
      calc (Xx * ux + Xy * uy) ^ 2 ≤ (Xx ^ 2 + Xy ^ 2) * (ux ^ 2 + uy ^ 2) := h1'
        _ ≤ (T * L) * 1 := Nat.mul_le_mul hX hu
        _ = T * L := by ring
    have hsq : (2 * (Xx * ux + Xy * uy)) ^ 2 ≤ (2 * L - 1) ^ 2 := by
      have : ((2 * (Xx * ux + Xy * uy) : ℕ) : ℤ) ^ 2 ≤ ((2 * L - 1 : ℕ) : ℤ) ^ 2 := by
        have hdot' : ((Xx * ux + Xy * uy : ℕ) : ℤ) ^ 2 ≤ (T : ℤ) * L := by exact_mod_cast hdot
        have hL' : (T : ℤ) + 4 ≤ L := by exact_mod_cast hL
        have h2L : ((2 * L - 1 : ℕ) : ℤ) = 2 * (L : ℤ) - 1 := by omega
        rw [h2L]
        push_cast
        nlinarith
      exact_mod_cast this
    have h2 : 2 * (Xx * ux + Xy * uy) ≤ 2 * L - 1 := (Nat.pow_le_pow_iff_left (by norm_num)).1 hsq
    have : (Xx + ux) ^ 2 + (Xy + uy) ^ 2 = (Xx ^ 2 + Xy ^ 2) + 2 * (Xx * ux + Xy * uy) + (ux ^ 2 + uy ^ 2) := by
      ring
    rw [this]
    have hTD : (T + 2) * L ≤ D * L := Nat.mul_le_mul_right _ hD
    have hadd : (T + 2) * L = T * L + 2 * L := by ring
    omega

/-- Two adjacent moves on top of a bounded vector sum add at most `+ 4` to the constant. -/
theorem join2_vec {Xx Xy ux uy T L D : ℕ} (hX : Xx ^ 2 + Xy ^ 2 ≤ T * L)
    (hu : ux ^ 2 + uy ^ 2 ≤ 4) (htriv : (Xx + ux) ^ 2 + (Xy + uy) ^ 2 ≤ (L - 1) ^ 2)
    (hD : T + 4 ≤ D) : (Xx + ux) ^ 2 + (Xy + uy) ^ 2 ≤ D * L := by
  by_cases hsm : L ≤ D + 1
  · calc (Xx + ux) ^ 2 + (Xy + uy) ^ 2 ≤ (L - 1) ^ 2 := htriv
      _ = (L - 1) * (L - 1) := by ring
      _ ≤ D * L := Nat.mul_le_mul (by omega) (by omega)
  · have hL : T + 6 ≤ L := by omega
    have hdot : (Xx * ux + Xy * uy) ^ 2 ≤ 4 * T * L := by
      have h1 : ((Xx : ℤ) * ux + Xy * uy) ^ 2 ≤ ((Xx : ℤ) ^ 2 + Xy ^ 2) * ((ux : ℤ) ^ 2 + uy ^ 2) := by
        nlinarith [sq_nonneg ((Xx : ℤ) * uy - Xy * ux)]
      have h1' : (Xx * ux + Xy * uy) ^ 2 ≤ (Xx ^ 2 + Xy ^ 2) * (ux ^ 2 + uy ^ 2) := by
        exact_mod_cast h1
      calc (Xx * ux + Xy * uy) ^ 2 ≤ (Xx ^ 2 + Xy ^ 2) * (ux ^ 2 + uy ^ 2) := h1'
        _ ≤ (T * L) * 4 := Nat.mul_le_mul hX hu
        _ = 4 * T * L := by ring
    have hsq : (2 * (Xx * ux + Xy * uy)) ^ 2 ≤ (4 * L - 4) ^ 2 := by
      have : ((2 * (Xx * ux + Xy * uy) : ℕ) : ℤ) ^ 2 ≤ ((4 * L - 4 : ℕ) : ℤ) ^ 2 := by
        have hdot' : ((Xx * ux + Xy * uy : ℕ) : ℤ) ^ 2 ≤ 4 * (T : ℤ) * L := by exact_mod_cast hdot
        have hL' : (T : ℤ) + 6 ≤ L := by exact_mod_cast hL
        have h4L : ((4 * L - 4 : ℕ) : ℤ) = 4 * (L : ℤ) - 4 := by omega
        rw [h4L]
        push_cast
        nlinarith
      exact_mod_cast this
    have h2 : 2 * (Xx * ux + Xy * uy) ≤ 4 * L - 4 := (Nat.pow_le_pow_iff_left (by norm_num)).1 hsq
    have : (Xx + ux) ^ 2 + (Xy + uy) ^ 2 = (Xx ^ 2 + Xy ^ 2) + 2 * (Xx * ux + Xy * uy) + (ux ^ 2 + uy ^ 2) := by
      ring
    rw [this]
    have hTD : (T + 4) * L ≤ D * L := Nat.mul_le_mul_right _ hD
    have hadd : (T + 4) * L = T * L + 4 * L := by ring
    omega

/-- Segment across one adjacent junction `u -- v`: bounds add plus 2. -/
theorem d2sq_join1 {x u v y : Cell} {A B m n D : ℕ} (ha : d2sq x u ≤ A * m)
    (hb : d2sq v y ≤ B * n) (huv : Adj u v) (htriv : d2sq x y ≤ (m + n - 1) ^ 2)
    (hD : A + B + 2 ≤ D) : d2sq x y ≤ D * (m + n) := by
  have hx : dx x y ≤ (dx x u + dx v y) + dx u v := by
    have := dx_tri x u y; have := dx_tri u v y; omega
  have hy : dy x y ≤ (dy x u + dy v y) + dy u v := by
    have := dy_tri x u y; have := dy_tri u v y; omega
  have htr : dx x y ^ 2 + dy x y ^ 2 ≤ ((dx x u + dx v y) + dx u v) ^ 2 + ((dy x u + dy v y) + dy u v) ^ 2 :=
    Nat.add_le_add (Nat.pow_le_pow_left hx 2) (Nat.pow_le_pow_left hy 2)
  by_cases hsm : m + n ≤ D + 1
  · calc d2sq x y ≤ (m + n - 1) ^ 2 := htriv
      _ = (m + n - 1) * (m + n - 1) := by ring
      _ ≤ D * (m + n) := Nat.mul_le_mul (by omega) (by omega)
  · have hcs := cs2_vec ha hb
    have hu : dx u v ^ 2 + dy u v ^ 2 ≤ 1 := by simpa [d2sq] using (d2sq_adj huv).le
    have hL : A + B + 4 ≤ m + n := by omega
    have hdot : ((dx x u + dx v y) * dx u v + (dy x u + dy v y) * dy u v) ^ 2 ≤ (A + B) * (m + n) := by
      have h1 : (((dx x u + dx v y : ℕ) : ℤ) * dx u v + ((dy x u + dy v y : ℕ) : ℤ) * dy u v) ^ 2 ≤
          (((dx x u + dx v y : ℕ) : ℤ) ^ 2 + ((dy x u + dy v y : ℕ) : ℤ) ^ 2) *
            ((dx u v : ℤ) ^ 2 + (dy u v : ℤ) ^ 2) := by
        nlinarith [sq_nonneg (((dx x u + dx v y : ℕ) : ℤ) * dy u v - ((dy x u + dy v y : ℕ) : ℤ) * dx u v)]
      have h1' : ((dx x u + dx v y) * dx u v + (dy x u + dy v y) * dy u v) ^ 2 ≤
          ((dx x u + dx v y) ^ 2 + (dy x u + dy v y) ^ 2) * (dx u v ^ 2 + dy u v ^ 2) := by
        exact_mod_cast h1
      calc _ ≤ ((dx x u + dx v y) ^ 2 + (dy x u + dy v y) ^ 2) * (dx u v ^ 2 + dy u v ^ 2) := h1'
        _ ≤ ((A + B) * (m + n)) * 1 := Nat.mul_le_mul hcs hu
        _ = (A + B) * (m + n) := by ring
    have hsq : (2 * ((dx x u + dx v y) * dx u v + (dy x u + dy v y) * dy u v)) ^ 2 ≤ (2 * (m + n) - 1) ^ 2 := by
      have : ((2 * ((dx x u + dx v y) * dx u v + (dy x u + dy v y) * dy u v) : ℕ) : ℤ) ^ 2 ≤
          ((2 * (m + n) - 1 : ℕ) : ℤ) ^ 2 := by
        have hd' : (((dx x u + dx v y) * dx u v + (dy x u + dy v y) * dy u v : ℕ) : ℤ) ^ 2 ≤
            ((A + B : ℕ) : ℤ) * ((m + n : ℕ) : ℤ) := by exact_mod_cast hdot
        have hL' : ((A + B : ℕ) : ℤ) + 4 ≤ ((m + n : ℕ) : ℤ) := by exact_mod_cast hL
        have h2L : ((2 * (m + n) - 1 : ℕ) : ℤ) = 2 * ((m + n : ℕ) : ℤ) - 1 := by omega
        rw [h2L]
        push_cast
        nlinarith
      exact_mod_cast this
    have h2 : 2 * ((dx x u + dx v y) * dx u v + (dy x u + dy v y) * dy u v) ≤ 2 * (m + n) - 1 :=
      (Nat.pow_le_pow_iff_left (by norm_num)).1 hsq
    have hexp : ((dx x u + dx v y) + dx u v) ^ 2 + ((dy x u + dy v y) + dy u v) ^ 2 =
        ((dx x u + dx v y) ^ 2 + (dy x u + dy v y) ^ 2) +
        2 * ((dx x u + dx v y) * dx u v + (dy x u + dy v y) * dy u v) + (dx u v ^ 2 + dy u v ^ 2) := by
      ring
    have hTD : (A + B + 2) * (m + n) ≤ D * (m + n) := Nat.mul_le_mul_right _ hD
    have hadd : (A + B + 2) * (m + n) = (A + B) * (m + n) + 2 * (m + n) := by ring
    unfold d2sq at *
    omega

/-- Weighted 2D vector AM-GM: `(α + β) (β |a|² + α |b|²) ≥ α β |a + b|²`. -/
theorem amgm_vec {ax ay bx by' α β : ℕ} :
    α * β * ((ax + bx) ^ 2 + (ay + by') ^ 2) ≤ (α + β) * (β * (ax ^ 2 + ay ^ 2) + α * (bx ^ 2 + by' ^ 2)) := by
  have : ((α : ℤ) * β) * (((ax : ℤ) + bx) ^ 2 + ((ay : ℤ) + by') ^ 2) ≤
      ((α : ℤ) + β) * ((β : ℤ) * ((ax : ℤ) ^ 2 + ay ^ 2) + (α : ℤ) * ((bx : ℤ) ^ 2 + by' ^ 2)) := by
    nlinarith [sq_nonneg ((β : ℤ) * ax - (α : ℤ) * bx), sq_nonneg ((β : ℤ) * ay - (α : ℤ) * by')]
  exact_mod_cast this

/-- Corner `case2b` prefix/suffix bound combining box diameter (`d2sq ≤ 20 N`)
with 2D vector Cauchy–Schwarz (`3 |X|² ≤ 10 N`, `|Y|² ≤ 15 M`, 1 junction move)
to keep the prefix constant at `15`. -/
theorem num_box_corner {x u v y : Cell} {N M : ℕ} (hX : 3 * d2sq x u ≤ 10 * N)
    (hY : d2sq v y ≤ 15 * M) (huv : Adj u v) (hbox : d2sq x y ≤ 20 * N)
    (htriv : d2sq x y ≤ (N + M - 1) ^ 2) : d2sq x y ≤ 15 * (N + M) := by
  by_cases hsm : N + M ≤ 16
  · calc d2sq x y ≤ (N + M - 1) ^ 2 := htriv
      _ = (N + M - 1) * (N + M - 1) := by ring
      _ ≤ 15 * (N + M) := Nat.mul_le_mul (by omega) (by omega)
  by_cases hbig : 20 * N ≤ 15 * (N + M)
  · exact hbox.trans hbig
  · -- `N + M ≥ 17` and `15 (N + M) < 20 N` ⇒ `N ≥ 13` and `3 M < N`.
    have hN : 13 ≤ N := by omega
    have hM : 3 * M ≤ N := by omega
    have hx : dx x y ≤ (dx x u + dx u v) + dx v y := by
      have := dx_tri x u y; have := dx_tri u v y; omega
    have hy : dy x y ≤ (dy x u + dy u v) + dy v y := by
      have := dy_tri x u y; have := dy_tri u v y; omega
    -- Combine `X` and `u -- v` with `α = 7, β = 1`: `7 |X + u|² ≤ 8 (|X|² + 7 |u|²)`.
    have hw := amgm_vec (ax := dx x u) (ay := dy x u) (bx := dx u v) (by' := dy u v) (α := 7) (β := 1)
    have hu : dx u v ^ 2 + dy u v ^ 2 = 1 := d2sq_adj huv
    -- Combine `(X + u)` and `Y` with `α = 1, β = 1`: `|(X + u) + Y|² ≤ 2 (|X + u|² + |Y|²)`.
    have hz := amgm_vec (ax := dx x u + dx u v) (ay := dy x u + dy u v) (bx := dx v y) (by' := dy v y)
      (α := 1) (β := 1)
    have htr : d2sq x y ≤ ((dx x u + dx u v) + dx v y) ^ 2 + ((dy x u + dy u v) + dy v y) ^ 2 :=
      Nat.add_le_add (Nat.pow_le_pow_left hx 2) (Nat.pow_le_pow_left hy 2)
    unfold d2sq at hX hY
    -- Multiply by 21: `21 * d2sq x y ≤ 42 * |X+u|^2 + 42 * |Y|^2 ≤ 48 * |X|^2 + 336 + 42 * |Y|^2`
    -- `≤ 160 * N + 336 + 630 * M`; with `13 ≤ N` and `3 * M ≤ N`, check `160 N + 336 + 630 M ≤ 315 (N + M)`:
    -- `336 + 315 M ≤ 155 N`, and since `3 M ≤ N`, `315 M ≤ 105 N` ⇒ need `336 ≤ 50 N` (true for `N ≥ 7`!).
    have hkey : 21 * d2sq x y ≤ 21 * (15 * (N + M)) := by nlinarith
    exact Nat.le_of_mul_le_mul_left hkey (by norm_num)

/-! ## Prefix / suffix helpers -/

theorem prefix_head? {α : Type*} {S P : List α} (h : S <+: P) (hS : S ≠ []) :
    S.head? = P.head? := by
  obtain ⟨t, rfl⟩ := h; rw [List.head?_append_of_ne_nil _ hS]

theorem suffix_getLast? {α : Type*} {S P : List α} (h : S <:+ P) (hS : S ≠ []) :
    S.getLast? = P.getLast? := by
  obtain ⟨t, rfl⟩ := h; rw [List.getLast?_append_of_ne_nil _ hS]

/-! ## Maps and reversal -/

theorem SegLE.map {C : ℕ} {f : Cell → Cell} {S : List Cell} (h : SegLE C S)
    (hf : ∀ x ∈ S, ∀ y ∈ S, d2sq (f x) (f y) = d2sq x y) : SegLE C (S.map f) := by
  intro x y hx hy
  rw [List.head?_map, Option.map_eq_some_iff] at hx
  rw [List.getLast?_map, Option.map_eq_some_iff] at hy
  obtain ⟨x', hx', rfl⟩ := hx
  obtain ⟨y', hy', rfl⟩ := hy
  rw [hf x' (List.mem_of_mem_head? hx') y' (List.mem_of_getLast? hy'), List.length_map]
  exact h x' y' hx' hy'

theorem DilInv.map {f : Cell → Cell} {P : List Cell} (hP : DilInv P)
    (hf : ∀ x ∈ P, ∀ y ∈ P, d2sq (f x) (f y) = d2sq x y) : DilInv (P.map f) := by
  obtain ⟨p1, s1, g1⟩ := hP
  refine ⟨fun S hS => ?_, fun S hS => ?_, fun S hS => ?_⟩
  · obtain ⟨m, hm, rfl⟩ := prefix_map_inv hS
    exact (p1 m hm).map (fun x hx y hy => hf x (hm.subset hx) y (hm.subset hy))
  · obtain ⟨m, hm, rfl⟩ := suffix_map_inv hS
    exact (s1 m hm).map (fun x hx y hy => hf x (hm.subset hx) y (hm.subset hy))
  · obtain ⟨m, hm, rfl⟩ := infix_map_inv hS
    exact (g1 m hm).map (fun x hx y hy => hf x (hm.subset hx) y (hm.subset hy))

theorem SegLE.reverse {C : ℕ} {S : List Cell} (h : SegLE C S) : SegLE C S.reverse := by
  intro x y hx hy
  rw [List.head?_reverse] at hx
  rw [List.getLast?_reverse] at hy
  rw [d2sq_comm, List.length_reverse]
  exact h y x hy hx

theorem DilInv.reverse {P : List Cell} (hP : DilInv P) : DilInv P.reverse := by
  obtain ⟨p1, s1, g1⟩ := hP
  refine ⟨fun S hS => ?_, fun S hS => ?_, fun S hS => ?_⟩
  · have h : S.reverse <:+ P := by
      rw [← List.reverse_reverse S] at hS; exact List.reverse_prefix.1 hS
    simpa using (s1 _ h).reverse
  · have h : S.reverse <+: P := by
      rw [← List.reverse_reverse S] at hS; exact List.reverse_suffix.1 hS
    simpa using (p1 _ h).reverse
  · have h : S.reverse <:+: P := by
      rw [← List.reverse_reverse S] at hS; exact List.reverse_infix.1 hS
    simpa using (g1 _ h).reverse

/-! ## Box facts -/

theorem cover_length {B : Box} {a b : Cell} {P : List Cell} (h : Cover B [(a, b)] [P]) :
    P.length = B.w * B.h := by
  classical
  have hnd : P.Nodup := by simpa using h.2.1
  have hmem : ∀ p, p ∈ P ↔ B.mem p := fun p => by simpa using h.2.2 p
  have hfs : P.toFinset = Finset.Ico B.x0 (B.x0 + B.w) ×ˢ Finset.Ico B.y0 (B.y0 + B.h) := by
    ext p
    simp only [List.mem_toFinset, hmem, Box.mem, Finset.mem_product, Finset.mem_Ico]
    omega
  rw [← List.toFinset_card_of_nodup hnd, hfs, Finset.card_product, Nat.card_Ico, Nat.card_Ico,
    Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]

/-- Every cover of a `ShapeOK` box has Euclidean fatness `3 · d2sq ≤ 10 · |P|`. -/
theorem diam2_box {B : Box} {a b : Cell} {P : List Cell} (hc : Cover B [(a, b)] [P])
    (hs : ShapeOK B) : Diam2LE 10 3 P := by
  intro x hx y hy
  have hx' := (hc.2.2 x).1 (by simpa using hx)
  have hy' := (hc.2.2 y).1 (by simpa using hy)
  rw [cover_length hc]
  calc 3 * d2sq x y ≤ 3 * (B.w ^ 2 + B.h ^ 2) := Nat.mul_le_mul_left _ (d2sq_box_wh hx' hy')
    _ ≤ 10 * (B.w * B.h) := euclid_sq_le_ten_thirds hs.2.2.1 hs.2.2.2

/-- Every path covering a box of sides `≤ 11` has `DilInv` directly from the box diameter. -/
theorem DilInv.ofLeaf {B : Box} {a b : Cell} {P : List Cell} (hc : Cover B [(a, b)] [P])
    (hw : B.w ≤ 11) (hh : B.h ≤ 11) : DilInv P := by
  have hch := hc.path.2.2
  have hmem : ∀ p ∈ P, B.mem p := fun p hp => (hc.2.2 p).1 (by simpa using hp)
  have hK : (B.w - 1) ^ 2 + (B.h - 1) ^ 2 ≤ 15 ^ 2 := by
    calc (B.w - 1) ^ 2 + (B.h - 1) ^ 2 ≤ 10 ^ 2 + 10 ^ 2 :=
          Nat.add_le_add (Nat.pow_le_pow_left (by omega) 2) (Nat.pow_le_pow_left (by omega) 2)
      _ ≤ 15 ^ 2 := by norm_num
  have h15 : ∀ S, S <:+: P → SegLE 15 S := fun S hS =>
    seg_box_euclid (hch.infix hS) (fun p hp => hmem p (hS.subset hp)) hK
  exact ⟨fun S hS => h15 S hS.isInfix, fun S hS => h15 S hS.isInfix,
    fun S hS x y hx hy => (h15 S hS x y hx hy).trans (Nat.mul_le_mul_right _ (by norm_num))⟩

/-! ## Join helpers for `DilInv` -/

/-- Segment bound `32` across one junction between two `DilInv` chains. -/
theorem dil_seg2 {P Q : List Cell} {u v : Cell} (hP : DilInv P) (hQ : DilInv Q)
    (hch : (P ++ Q).IsChain Adj) (hu : P.getLast? = some u) (hv : Q.head? = some v)
    (huv : Adj u v) : ∀ S, S <:+: P ++ Q → SegLE 32 S := by
  intro S hS x y hx hy
  rcases infix_append_cases hS with h | h | ⟨S1, S2, rfl, h1, h2⟩
  · exact hP.2.2 S h x y hx hy
  · exact hQ.2.2 S h x y hx hy
  · by_cases e1 : S1 = []
    · subst e1; rw [List.nil_append] at hx hy ⊢; exact hQ.2.2 S2 h2.isInfix x y hx hy
    by_cases e2 : S2 = []
    · subst e2; rw [List.append_nil] at hx hy ⊢; exact hP.2.2 S1 h1.isInfix x y hx hy
    have hx1 : S1.head? = some x := by rw [← hx, List.head?_append_of_ne_nil _ e1]
    have hy2 : S2.getLast? = some y := by rw [← hy, List.getLast?_append_of_ne_nil _ e2]
    have hu1 : S1.getLast? = some u := by rw [suffix_getLast? h1 e1, hu]
    have hv2 : S2.head? = some v := by rw [prefix_head? h2 e2, hv]
    have ha := hP.2.1 S1 h1 x u hx1 hu1
    have hb := hQ.1 S2 h2 v y hv2 hy2
    have htriv := chain_d2sq (hch.infix hS) hx hy
    rw [List.length_append] at htriv ⊢
    exact d2sq_join1 ha hb huv htriv (by norm_num)

/-- Segment bound `32` over three pieces `P1 ++ P2 ++ P3` when every pair of
cells in the union has `d2sq ≤ 32 · |P2|`. -/
theorem dil_seg3 {P1 P2 P3 : List Cell} {u1 v1 u2 v2 : Cell} (h1 : DilInv P1) (h2 : DilInv P2)
    (h3 : DilInv P3) (hch : (P1 ++ P2 ++ P3).IsChain Adj)
    (hu1 : P1.getLast? = some u1) (hv1 : P2.head? = some v1) (a1 : Adj u1 v1)
    (hu2 : P2.getLast? = some u2) (hv2 : P3.head? = some v2) (a2 : Adj u2 v2)
    (hmid : ∀ x ∈ P1 ++ P2 ++ P3, ∀ y ∈ P1 ++ P2 ++ P3, d2sq x y ≤ 32 * P2.length) :
    ∀ S, S <:+: P1 ++ P2 ++ P3 → SegLE 32 S := by
  have hP2ne : P2 ≠ [] := by rintro rfl; simp at hv1
  have ch12 : (P1 ++ P2).IsChain Adj := (List.isChain_append.1 hch).1
  have ch23 : (P2 ++ P3).IsChain Adj := by
    rw [List.append_assoc] at hch; exact (List.isChain_append.1 hch).2.1
  have g12 := dil_seg2 h1 h2 ch12 hu1 hv1 a1
  have g23 := dil_seg2 h2 h3 ch23 hu2 hv2 a2
  intro S hS x y hx hy
  rw [List.append_assoc] at hS
  rcases infix_append_cases hS with h | h | ⟨S1, S2, rfl, hs1, hs2⟩
  · exact h1.2.2 S h x y hx hy
  · exact g23 S h x y hx hy
  · by_cases e1 : S1 = []
    · subst e1; rw [List.nil_append] at hx hy ⊢; exact g23 S2 hs2.isInfix x y hx hy
    by_cases e2 : S2 = []
    · subst e2; rw [List.append_nil] at hx hy ⊢; exact h1.2.2 S1 hs1.isInfix x y hx hy
    rcases List.prefix_or_prefix_of_prefix hs2 (List.prefix_append P2 P3) with hp | hp
    · -- ends inside P2
      have hS12 : S1 ++ S2 <:+: P1 ++ P2 := by
        obtain ⟨a, ha⟩ := hs1; obtain ⟨b, hb⟩ := hp
        exact ⟨a, b, by rw [← ha, ← hb]; simp [List.append_assoc]⟩
      exact g12 (S1 ++ S2) hS12 x y hx hy
    · -- contains all of P2
      have hmem : ∀ p ∈ S1 ++ S2, p ∈ P1 ++ P2 ++ P3 := by
        intro p hp
        have := hS.subset hp
        rwa [List.append_assoc]
      have hx' := hmem x (List.mem_of_mem_head? hx)
      have hy' := hmem y (List.mem_of_getLast? hy)
      have hlen : P2.length ≤ (S1 ++ S2).length := by
        have := hp.length_le; simp only [List.length_append]; omega
      exact (hmid x hx' y hy').trans (Nat.mul_le_mul_left 32 hlen)

/-- Two-piece join when the whole box satisfies `d2sq ≤ 15 |P|` and `d2sq ≤ 15 |Q|`. -/
theorem dil_join2_box {P Q : List Cell} {u v : Cell} (hP : DilInv P) (hQ : DilInv Q)
    (hch : (P ++ Q).IsChain Adj) (hu : P.getLast? = some u) (hv : Q.head? = some v)
    (huv : Adj u v) (hp : ∀ x ∈ P ++ Q, ∀ y ∈ P ++ Q, d2sq x y ≤ 15 * P.length)
    (hq : ∀ x ∈ P ++ Q, ∀ y ∈ P ++ Q, d2sq x y ≤ 15 * Q.length) : DilInv (P ++ Q) := by
  refine ⟨?_, ?_, dil_seg2 hP hQ hch hu hv huv⟩
  · intro S hS x y hx hy
    rcases List.prefix_or_prefix_of_prefix hS (List.prefix_append P Q) with h | h
    · exact hP.1 S h x y hx hy
    · exact (hp x (hS.subset (List.mem_of_mem_head? hx)) y (hS.subset (List.mem_of_getLast? hy))).trans
        (Nat.mul_le_mul_left 15 h.length_le)
  · intro S hS x y hx hy
    rcases List.suffix_or_suffix_of_suffix hS (List.suffix_append P Q) with h | h
    · exact hQ.2.1 S h x y hx hy
    · exact (hq x (hS.subset (List.mem_of_mem_head? hx)) y (hS.subset (List.mem_of_getLast? hy))).trans
        (Nat.mul_le_mul_left 15 h.length_le)

/-- Three-piece join (`case3`) when the whole box satisfies `d2sq ≤ 15 |P1|`,
`d2sq ≤ 15 |P3|`, and `d2sq ≤ 32 |P2|`. -/
theorem dil_join3_box {P1 P2 P3 : List Cell} {u1 v1 u2 v2 : Cell} (h1 : DilInv P1) (h2 : DilInv P2)
    (h3 : DilInv P3) (hch : (P1 ++ P2 ++ P3).IsChain Adj)
    (hu1 : P1.getLast? = some u1) (hv1 : P2.head? = some v1) (a1 : Adj u1 v1)
    (hu2 : P2.getLast? = some u2) (hv2 : P3.head? = some v2) (a2 : Adj u2 v2)
    (hp1 : ∀ x ∈ P1 ++ P2 ++ P3, ∀ y ∈ P1 ++ P2 ++ P3, d2sq x y ≤ 15 * P1.length)
    (hp3 : ∀ x ∈ P1 ++ P2 ++ P3, ∀ y ∈ P1 ++ P2 ++ P3, d2sq x y ≤ 15 * P3.length)
    (hp2 : ∀ x ∈ P1 ++ P2 ++ P3, ∀ y ∈ P1 ++ P2 ++ P3, d2sq x y ≤ 32 * P2.length) :
    DilInv (P1 ++ P2 ++ P3) := by
  refine ⟨?_, ?_, dil_seg3 h1 h2 h3 hch hu1 hv1 a1 hu2 hv2 a2 hp2⟩
  · intro S hS x y hx hy
    rw [List.append_assoc] at hS
    rcases List.prefix_or_prefix_of_prefix hS (List.prefix_append P1 (P2 ++ P3)) with h | h
    · exact h1.1 S h x y hx hy
    · have hsub : ∀ p ∈ S, p ∈ P1 ++ P2 ++ P3 := fun p hp => by
        have := hS.subset hp; rwa [List.append_assoc]
      exact (hp1 x (hsub x (List.mem_of_mem_head? hx)) y (hsub y (List.mem_of_getLast? hy))).trans
        (Nat.mul_le_mul_left 15 h.length_le)
  · intro S hS x y hx hy
    rcases List.suffix_or_suffix_of_suffix hS (List.suffix_append (P1 ++ P2) P3) with h | h
    · exact h3.2.1 S h x y hx hy
    · exact (hp3 x (hS.subset (List.mem_of_mem_head? hx)) y (hS.subset (List.mem_of_getLast? hy))).trans
        (Nat.mul_le_mul_left 15 h.length_le)

/-! ## Translation invariance of `solve` and kernel check for `case2b` leaf strips -/

theorem flipK_tr (o q p : Cell) : flipK (tr o q) (tr o p) = flipK q p := by
  unfold flipK col tr; simp only
  by_cases h : (q.1 + q.2) % 2 = (p.1 + p.2) % 2
  · have h' : (q.1 + o.1 + (q.2 + o.2)) % 2 = (p.1 + o.1 + (p.2 + o.2)) % 2 := by omega
    simp [h, h']
  · have h' : (q.1 + o.1 + (q.2 + o.2)) % 2 ≠ (p.1 + o.1 + (p.2 + o.2)) % 2 := by omega
    simp [h, h']

theorem tr_box_mem {x0 y0 w h : ℕ} {p : Cell} (hp : (⟨0, 0, w, h⟩ : Box).mem p) :
    (⟨x0, y0, w, h⟩ : Box).mem (tr (x0, y0) p) := by
  simp only [Box.mem, tr] at hp ⊢; omega

theorem toO_tr (x0 y0 w h : ℕ) (p : Cell) : toO ⟨x0, y0, w, h⟩ (tr (x0, y0) p) = p := by
  unfold toO tr; exact Prod.ext (by simp) (by simp)

/-- Linear-time prefix and suffix Euclidean dilation checker. -/
def preCheck (C : ℕ) (a : Cell) : ℕ → List Cell → Bool
  | _, [] => true
  | k, p :: rest => decide (d2sq a p ≤ C * k) && preCheck C a (k + 1) rest

theorem preCheck_sound {C : ℕ} {a : Cell} :
    ∀ (k : ℕ) (L : List Cell), preCheck C a k L = true →
      ∀ (S : List Cell) (y : Cell), S <+: L → S.getLast? = some y →
        d2sq a y ≤ C * (k + S.length - 1)
  | _, [], _, S, y, hS, hy => by
    have : S = [] := List.prefix_nil.1 hS; subst this; simp at hy
  | k, p :: rest, hok, S, y, hS, hy => by
    simp only [preCheck, Bool.and_eq_true, decide_eq_true_eq] at hok
    cases S with
    | nil => simp at hy
    | cons s S' =>
      obtain ⟨rfl, hS'⟩ := List.cons_prefix_cons.1 hS
      cases S' with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at hy
        subst hy
        simpa using hok.1
      | cons s2 S'' =>
        rw [List.getLast?_cons_cons] at hy
        have ih := preCheck_sound (k + 1) rest hok.2 (s2 :: S'') y hS' hy
        simpa [Nat.add_assoc, Nat.add_comm] using ih

theorem preCheck_preB {C : ℕ} {P : List Cell}
    (h : (match P with | [] => true | a :: _ => preCheck C a 1 P) = true) :
    ∀ S, S <+: P → SegLE C S := by
  cases P with
  | nil => intro S hS x y hx _; have := List.prefix_nil.1 hS; subst this; simp at hx
  | cons a rest =>
    intro S hS x y hx hy
    have hne : S ≠ [] := by rintro rfl; simp at hx
    have hx' : x = a := by
      have := prefix_head? hS hne
      rw [hx, List.head?_cons] at this
      exact Option.some.inj this
    subst x
    simpa using preCheck_sound 1 (a :: rest) h S y hS hy

def preSufOK (C : ℕ) (P : List Cell) : Bool :=
  (match P with | [] => true | a :: _ => preCheck C a 1 P) &&
  (match P.reverse with | [] => true | b :: _ => preCheck C b 1 P.reverse)

theorem preSufOK_sound {C : ℕ} {P : List Cell} (h : preSufOK C P = true) :
    (∀ S, S <+: P → SegLE C S) ∧ (∀ S, S <:+ P → SegLE C S) := by
  unfold preSufOK at h
  simp only [Bool.and_eq_true] at h
  refine ⟨preCheck_preB h.1, fun S hS => ?_⟩
  have hr : S.reverse <+: P.reverse := List.reverse_prefix.2 (by simpa using hS)
  simpa using (preCheck_preB h.2 S.reverse hr).reverse

/-- Check `case2b` leaf strip (`cs ≤ 11 ∧ h ≤ 11`) on the origin box `w × h`
for all valid bottom-left `a` and top-left `b`. -/
def c2bLeafCheck : Bool :=
  (List.range 8).all fun hi =>
    let h := hi + 4
    (List.range 12).all fun wi =>
      let w := wi + 12
      if w ≤ 3 * h ∧ cs2b w h ≤ 11 ∧ ¬ (2 * w ≤ 3 * h) ∧ ¬ Ok2a w h then
        [(0, 0), (1, 0), (0, 1)].all fun a =>
          [(0, h - 1), (1, h - 1), (0, h - 2)].all fun b =>
            if decide (Compat ⟨0, 0, w, h⟩ a b) then
              preSufOK 15 (case2b stPath ⟨0, 0, w, h⟩ a b)
            else true
      else true

theorem c2bLeafCheck_ok : c2bLeafCheck = true := by decide +kernel

theorem c2bLeaf_preSuf {w h : ℕ} {a b : Cell} (hh4 : 4 ≤ h) (hh11 : h ≤ 11) (hw12 : 12 ≤ w)
    (h3 : w ≤ 3 * h) (hcs : cs2b w h ≤ 11) (hn3 : ¬ 2 * w ≤ 3 * h) (hn2a : ¬ Ok2a w h)
    (hc : Compat ⟨0, 0, w, h⟩ a b) (ha : a = (0, 0) ∨ a = (1, 0) ∨ a = (0, 1))
    (hb : b = (0, h - 1) ∨ b = (1, h - 1) ∨ b = (0, h - 2)) :
    (∀ S, S <+: case2b stPath ⟨0, 0, w, h⟩ a b → SegLE 15 S) ∧
    (∀ S, S <:+ case2b stPath ⟨0, 0, w, h⟩ a b → SegLE 15 S) := by
  have hw23 : w ≤ 23 := by
    have := cs2b_spec w h
    omega
  have h0 := c2bLeafCheck_ok
  unfold c2bLeafCheck at h0
  simp only [List.all_eq_true, List.mem_range] at h0
  have h1 := h0 (h - 4) (by omega) (w - 12) (by omega)
  have eh : h - 4 + 4 = h := by omega
  have ew : w - 12 + 12 = w := by omega
  rw [eh, ew] at h1
  simp only [h3, hcs, hn3, hn2a, not_false_eq_true, and_self, ↓reduceIte,
    List.all_eq_true, List.mem_cons] at h1
  have h2 := h1 a (by rcases ha with rfl | rfl | rfl <;> simp) b (by rcases hb with rfl | rfl | rfl <;> simp)
  simp only [hc, decide_true, ↓reduceIte] at h2
  exact preSufOK_sound h2

/-- Shift a box by `(ox, oy)`. -/
def boxShift (ox oy : ℕ) (B : Box) : Box := ⟨B.x0 + ox, B.y0 + oy, B.w, B.h⟩

theorem toO_shift (ox oy : ℕ) (B : Box) (p : Cell) :
    toO (boxShift ox oy B) (tr (ox, oy) p) = toO B p := by
  unfold toO boxShift tr; exact Prod.ext (by simp; omega) (by simp; omega)

theorem boxShift_mem {ox oy : ℕ} {B : Box} {p : Cell} (h : B.mem p) :
    (boxShift ox oy B).mem (tr (ox, oy) p) := by
  simp only [boxShift, Box.mem, tr] at h ⊢; omega

theorem refl_shift {ox oy : ℕ} {B : Box} {p : Cell} (hp : B.mem p) :
    (boxShift ox oy B).refl (tr (ox, oy) p) = tr (ox, oy) (B.refl p) := by
  simp only [Box.mem] at hp
  unfold Box.refl boxShift tr; exact Prod.ext (by simp; omega) (by simp)

theorem reflY_shift {ox oy : ℕ} {B : Box} {p : Cell} (hp : B.mem p) :
    (boxShift ox oy B).reflY (tr (ox, oy) p) = tr (ox, oy) (B.reflY p) := by
  simp only [Box.mem] at hp
  unfold Box.reflY boxShift tr; exact Prod.ext (by simp) (by simp; omega)

theorem sPath_shift (ox oy : ℕ) (B : Box) (a b : Cell) (i : ℕ) :
    sPath (boxShift ox oy B) (tr (ox, oy) a) (tr (ox, oy) b) i =
      (sPath B a b i).map (tr (ox, oy)) := by
  unfold sPath
  rw [toO_shift, toO_shift]
  simp only [boxShift]
  generalize stripPaths0 (cs2b B.w B.h) B.h (toO B a) (toO B b) = L
  cases L with
  | nil => simp
  | cons P1 rest =>
    cases i with
    | zero =>
      simp only [List.map_cons, List.getD_cons_zero, List.map_map]
      refine List.map_congr_left fun p _ => ?_
      unfold tr; simp only [Function.comp_apply, Prod.mk.injEq]; constructor <;> omega
    | succ i =>
      cases rest with
      | nil => simp
      | cons P2 rest2 =>
        cases i with
        | zero =>
          simp only [List.map_cons, List.getD_cons_succ, List.getD_cons_zero, List.map_map]
          refine List.map_congr_left fun p _ => ?_
          unfold tr; simp only [Function.comp_apply, Prod.mk.injEq]; constructor <;> omega
        | succ i =>
          simp only [List.map_cons, List.getD_cons_succ]
          induction rest2 generalizing i with
          | nil => simp
          | cons P3 r3 ih =>
            cases i with
            | zero =>
              simp only [List.map_cons, List.getD_cons_zero, List.map_map]
              refine List.map_congr_left fun p _ => ?_
              unfold tr; simp only [Function.comp_apply, Prod.mk.injEq]; constructor <;> omega
            | succ i =>
              simp only [List.map_cons, List.getD_cons_succ]; exact ih i

theorem leafPath_shift (ox oy : ℕ) (B : Box) (a b : Cell) :
    leafPath (boxShift ox oy B) (tr (ox, oy) a) (tr (ox, oy) b) =
      (leafPath B a b).map (tr (ox, oy)) := by
  unfold leafPath
  rw [toO_shift, toO_shift, List.map_map]
  refine List.map_congr_left fun p _ => ?_
  unfold tr boxShift; simp only [Function.comp_apply, Prod.mk.injEq]; constructor <;> omega

theorem solve_shift_fuel : ∀ (n m ox oy : ℕ) (B : Box) (a b : Cell),
    Inv1 B a b → B.w + B.h ≤ n → B.w + B.h ≤ m →
    solve n (boxShift ox oy B) (tr (ox, oy) a) (tr (ox, oy) b) =
      (solve m B a b).map (tr (ox, oy))
  | 0, _, _, _, B, _, _, hi, hn, _ => by obtain ⟨⟨s1, -, -, -⟩, -⟩ := hi; omega
  | _ + 1, 0, _, _, B, _, _, hi, _, hm => by obtain ⟨⟨s1, -, -, -⟩, -⟩ := hi; omega
  | n + 1, m + 1, ox, oy, B, a, b, hi, hn, hm => by
    have hcore : ∀ (ox oy : ℕ) (B : Box) (a b : Cell), Inv1 B a b → B.h ≤ B.w →
        B.w + B.h ≤ n + 1 → B.w + B.h ≤ m + 1 →
        core (solve n) (boxShift ox oy B) (tr (ox, oy) a) (tr (ox, oy) b) =
          (core (solve m) B a b).map (tr (ox, oy)) := by
      intro ox oy B a b hi hhw hn hm
      have hcase3 : ∀ (ox oy : ℕ) (B : Box) (a b : Cell),
          8 ≤ B.w → 8 ≤ B.h → 2 * B.w ≤ 3 * B.h → 2 * B.h ≤ 3 * B.w →
          Compat B a b → NearC B (false, false) a → NearC B (true, false) b →
          B.w + B.h ≤ n + 1 → B.w + B.h ≤ m + 1 →
          case3 (solve n) (boxShift ox oy B) (tr (ox, oy) a) (tr (ox, oy) b) =
            (case3 (solve m) B a b).map (tr (ox, oy)) := by
        intro ox oy ⟨bx, by', bw, bh⟩ a b hw8 hh8 ha1 ha2 hc ha hb hn3 hm3
        dsimp only at hw8 hh8 ha1 ha2 hn3 hm3
        have hr := r3h_spec bh
        have h1 := c3_b1 hw8 hh8 ha1 ha2 hr (flipK_spec _ a) ha
        have h2 := c3_b2 hw8 hh8 ha1 ha2 hr (flipK_spec _ a) (flipK_spec _ b) hc
        have h3 := c3_b3 hw8 hh8 ha1 ha2 hr (flipK_spec _ b) hb
        obtain ⟨hre, hr1, hr2⟩ := hr
        have fk1 : flipK (bx + ox, by' + oy + r3h bh - 1) (tr (ox, oy) a) = flipK (bx, by' + r3h bh - 1) a := by
          have := flipK_tr (ox, oy) (bx, by' + r3h bh - 1) a
          simpa [tr, show by' + r3h bh - 1 + oy = by' + oy + r3h bh - 1 by omega] using this
        have fk2 : flipK (bx + ox + bw - 1, by' + oy + r3h bh - 1) (tr (ox, oy) b) =
            flipK (bx + bw - 1, by' + r3h bh - 1) b := by
          have := flipK_tr (ox, oy) (bx + bw - 1, by' + r3h bh - 1) b
          simpa [tr, show bx + bw - 1 + ox = bx + ox + bw - 1 by omega,
            show by' + r3h bh - 1 + oy = by' + oy + r3h bh - 1 by omega] using this
        have fk1b := (flipK_spec (bx, by' + r3h bh - 1) a).1
        have fk2b := (flipK_spec (bx + bw - 1, by' + r3h bh - 1) b).1
        unfold case3 h3j1v h3j2v h3j1u h3j2u boxShift Box.loy Box.hiy Box.lox Box.hix
        simp only [List.map_append, fk1, fk2]
        have e1 : (bx + ox + flipK (bx, by' + r3h bh - 1) a, by' + oy + r3h bh - 1) =
            tr (ox, oy) (bx + flipK (bx, by' + r3h bh - 1) a, by' + r3h bh - 1) := by
          simp only [tr, Prod.mk.injEq]; constructor <;> omega
        have e2 : (bx + ox + flipK (bx, by' + r3h bh - 1) a, by' + oy + r3h bh) =
            tr (ox, oy) (bx + flipK (bx, by' + r3h bh - 1) a, by' + r3h bh) := by
          simp only [tr, Prod.mk.injEq]; constructor <;> omega
        have e3 : (bx + ox + bw - 1 - flipK (bx + bw - 1, by' + r3h bh - 1) b, by' + oy + r3h bh) =
            tr (ox, oy) (bx + bw - 1 - flipK (bx + bw - 1, by' + r3h bh - 1) b, by' + r3h bh) := by
          simp only [tr, Prod.mk.injEq]; constructor <;> omega
        have e4 : (bx + ox + bw - 1 - flipK (bx + bw - 1, by' + r3h bh - 1) b, by' + oy + r3h bh - 1) =
            tr (ox, oy) (bx + bw - 1 - flipK (bx + bw - 1, by' + r3h bh - 1) b, by' + r3h bh - 1) := by
          simp only [tr, Prod.mk.injEq]; constructor <;> omega
        have eb2 : (⟨bx + ox, by' + oy + r3h bh, bw, bh - r3h bh⟩ : Box) =
            boxShift ox oy ⟨bx, by' + r3h bh, bw, bh - r3h bh⟩ := by
          simp only [boxShift, Box.mk.injEq, and_true, true_and]; omega
        have eb3 : (⟨bx + ox + bw / 2, by' + oy, bw - bw / 2, r3h bh⟩ : Box) =
            boxShift ox oy ⟨bx + bw / 2, by', bw - bw / 2, r3h bh⟩ := by
          simp only [boxShift, Box.mk.injEq, and_true]; omega
        rw [e1, e2, e3, e4, eb2, eb3]
        have s1 := solve_shift_fuel n m ox oy ⟨bx, by', bw / 2, r3h bh⟩ a
          (bx + flipK (bx, by' + r3h bh - 1) a, by' + r3h bh - 1) h1 (by dsimp only; omega) (by dsimp only; omega)
        have s2 := solve_shift_fuel n m ox oy ⟨bx, by' + r3h bh, bw, bh - r3h bh⟩
          (bx + flipK (bx, by' + r3h bh - 1) a, by' + r3h bh)
          (bx + bw - 1 - flipK (bx + bw - 1, by' + r3h bh - 1) b, by' + r3h bh) h2
          (by dsimp only; omega) (by dsimp only; omega)
        have s3 := solve_shift_fuel n m ox oy ⟨bx + bw / 2, by', bw - bw / 2, r3h bh⟩
          (bx + bw - 1 - flipK (bx + bw - 1, by' + r3h bh - 1) b, by' + r3h bh - 1) b h3
          (by dsimp only; omega) (by dsimp only; omega)
        simp only [boxShift] at s1
        rw [s1, s2, s3]
      have hstepB : ∀ (a1 b1 : Cell) (ay by' : Bool), 12 ≤ B.w → Compat B a1 b1 →
          NearC B (false, ay) a1 → NearC B (true, by') b1 →
          stepB (solve n) (boxShift ox oy B) (tr (ox, oy) a1) (tr (ox, oy) b1) =
            (stepB (solve m) B a1 b1).map (tr (ox, oy)) := by
        intro a1 b1 ay by' hw12 hc1 ha1 hb1
        obtain ⟨x0, y0, w, h⟩ := B
        dsimp only at hhw hw12 hn hm
        have hs' := hi.1
        obtain ⟨s1, s2, s3, s4⟩ := hs'
        dsimp only at s1 s2 s3 s4
        unfold stepB
        have hcond : ((tr (ox, oy) a1).2 ≤ y0 + oy + 1 ∧
            (tr (ox, oy) b1).2 ≤ y0 + oy + 1 ∧ 2 * w ≤ 3 * h) ↔
            (a1.2 ≤ y0 + 1 ∧ b1.2 ≤ y0 + 1 ∧ 2 * w ≤ 3 * h) := by simp only [tr]; omega
        simp only [boxShift, hcond]
        split_ifs with h3
        · have had := ha1.2; have hbd := hb1.2; have ham := ha1.1; have hbm := hb1.1
          simp only [Box.mem] at ham hbm
          cases ay <;> cases by' <;> simp only [Bool.cond_false, Bool.cond_true] at had hbd
          · exact hcase3 ox oy ⟨x0, y0, w, h⟩ a1 b1 (by dsimp only; omega) (by dsimp only; omega)
              h3.2.2 (by dsimp only; omega) hc1 ha1 hb1 hn hm
          · omega
          · omega
          · omega
        · have hlo := c1_lo ⟨s1, s2, s3, s4⟩ hhw hw12 (cut1_spec w h) (flipK_spec (x0 + cut1 w h - 1, y0) a1) ha1
          have hhi := c1_hi ⟨s1, s2, s3, s4⟩ hhw hw12 (cut1_spec w h) (flipK_spec (x0 + cut1 w h - 1, y0) a1) hc1 hb1
          have hcs := (cut1_spec w h).1
          have fk : flipK (x0 + ox + cut1 w h - 1, y0 + oy) (tr (ox, oy) a1) = flipK (x0 + cut1 w h - 1, y0) a1 := by
            have := flipK_tr (ox, oy) (x0 + cut1 w h - 1, y0) a1
            simpa [tr, show x0 + cut1 w h - 1 + ox = x0 + ox + cut1 w h - 1 by omega] using this
          unfold case1 j1v j1u Box.lox Box.hix
          simp only [List.map_append, fk]
          have e1 : (x0 + ox + cut1 w h - 1, y0 + oy + flipK (x0 + cut1 w h - 1, y0) a1) =
              tr (ox, oy) (x0 + cut1 w h - 1, y0 + flipK (x0 + cut1 w h - 1, y0) a1) := by
            simp only [tr, Prod.mk.injEq]; constructor <;> omega
          have e2 : (x0 + ox + cut1 w h, y0 + oy + flipK (x0 + cut1 w h - 1, y0) a1) =
              tr (ox, oy) (x0 + cut1 w h, y0 + flipK (x0 + cut1 w h - 1, y0) a1) := by
            simp only [tr, Prod.mk.injEq]; constructor <;> omega
          have eb2 : (⟨x0 + ox + cut1 w h, y0 + oy, w - cut1 w h, h⟩ : Box) =
              boxShift ox oy ⟨x0 + cut1 w h, y0, w - cut1 w h, h⟩ := by
            simp only [boxShift, Box.mk.injEq, and_true]; omega
          rw [e1, e2, eb2]
          have s1 := solve_shift_fuel n m ox oy ⟨x0, y0, cut1 w h, h⟩ a1
            (x0 + cut1 w h - 1, y0 + flipK (x0 + cut1 w h - 1, y0) a1) hlo (by dsimp only; omega) (by dsimp only; omega)
          have s2 := solve_shift_fuel n m ox oy ⟨x0 + cut1 w h, y0, w - cut1 w h, h⟩
            (x0 + cut1 w h, y0 + flipK (x0 + cut1 w h - 1, y0) a1) b1 hhi (by dsimp only; omega) (by dsimp only; omega)
          simp only [boxShift] at s1
          rw [s1, s2]
      have hstepF : ∀ (a1 b1 : Cell), Inv1 B a1 b1 → 12 ≤ B.w → First B a1 b1 →
          stepF (solve n) (boxShift ox oy B) (tr (ox, oy) a1) (tr (ox, oy) b1) =
            (stepF (solve m) B a1 b1).map (tr (ox, oy)) := by
        intro a1 b1 hi1 hw12 hf1
        obtain ⟨x0, y0, w, h⟩ := B
        obtain ⟨hs1, hc1, ⟨kax, kay⟩, ⟨kbx, kby⟩, hne1, ha1, hb1⟩ := hi1
        have had := ha1.2; have hbd := hb1.2; have ham := ha1.1; have hbm := hb1.1
        obtain ⟨s1, s2, s3, s4⟩ := hs1
        simp only [Box.mem] at ham hbm
        dsimp only at hhw hw12 hn hm s1 s2 s3 s4 had hbd
        unfold First at hf1
        dsimp only at hf1
        unfold stepF
        have hc_b1 : (tr (ox, oy) b1).1 ≤ x0 + ox + 1 ↔ b1.1 ≤ x0 + 1 := by simp only [tr]; omega
        have hc_top : (y0 + oy + h ≤ (tr (ox, oy) a1).2 + 2 ∧
            y0 + oy + h ≤ (tr (ox, oy) b1).2 + 2) ↔
            (y0 + h ≤ a1.2 + 2 ∧ y0 + h ≤ b1.2 + 2) := by simp only [tr]; omega
        simp only [boxShift, hc_b1, hc_top]
        by_cases hb1' : b1.1 ≤ x0 + 1
        · simp only [hb1', ↓reduceIte]
          by_cases h3t : 2 * w ≤ 3 * h
          · simp only [h3t, ↓reduceIte]
            -- transposed case3
            have hinvT : Inv1 (⟨x0, y0, w, h⟩ : Box).T a1.swap b1.swap :=
              Inv1.transpose ⟨⟨s1, s2, s3, s4⟩, hc1, (kax, kay), (kbx, kby), hne1, ha1, hb1⟩
            have hhaT : NearC (⟨x0, y0, w, h⟩ : Box).T (false, false) a1.swap := by
              cases kax <;> cases kay <;> cases kbx <;> cases kby <;>
                simp only [Bool.cond_false, Bool.cond_true] at had hbd <;>
                first | exact absurd rfl hne1 | (refine ⟨by simp [Box.mem, Box.T]; omega, by simp [cond, Box.T]; omega⟩)
            have hhbT : NearC (⟨x0, y0, w, h⟩ : Box).T (true, false) b1.swap := by
              cases kax <;> cases kay <;> cases kbx <;> cases kby <;>
                simp only [Bool.cond_false, Bool.cond_true] at had hbd <;>
                first | exact absurd rfl hne1 | (refine ⟨by simp [Box.mem, Box.T]; omega, by simp [cond, Box.T]; omega⟩)
            have hr := r3h_spec w
            have h8 : 8 ≤ h := by omega
            have h1 := c3_b1 (x0 := y0) (y0 := x0) (w := h) (h := w) h8 (by omega)
              (by omega) h3t hr (flipK_spec _ a1.swap) hhaT
            have h2 := c3_b2 (x0 := y0) (y0 := x0) (w := h) (h := w) h8 (by omega)
              (by omega) h3t hr (flipK_spec _ a1.swap) (flipK_spec _ b1.swap) hinvT.2.1
            have h3 := c3_b3 (x0 := y0) (y0 := x0) (w := h) (h := w) h8 (by omega)
              (by omega) h3t hr (flipK_spec _ b1.swap) hhbT
            obtain ⟨hre, hr1, hr2⟩ := hr
            have hswap_tr : ∀ p : Cell, (tr (ox, oy) p).swap = tr (oy, ox) p.swap := fun p => rfl
            have fk1 : flipK (y0 + oy, x0 + ox + r3h w - 1) (tr (ox, oy) a1).swap =
                flipK (y0, x0 + r3h w - 1) a1.swap := by
              rw [hswap_tr]
              have := flipK_tr (oy, ox) (y0, x0 + r3h w - 1) a1.swap
              simpa [tr, show x0 + r3h w - 1 + ox = x0 + ox + r3h w - 1 by omega] using this
            have fk2 : flipK (y0 + oy + h - 1, x0 + ox + r3h w - 1) (tr (ox, oy) b1).swap =
                flipK (y0 + h - 1, x0 + r3h w - 1) b1.swap := by
              rw [hswap_tr]
              have := flipK_tr (oy, ox) (y0 + h - 1, x0 + r3h w - 1) b1.swap
              simpa [tr, show y0 + h - 1 + oy = y0 + oy + h - 1 by omega,
                show x0 + r3h w - 1 + ox = x0 + ox + r3h w - 1 by omega] using this
            have fk1b := (flipK_spec (y0, x0 + r3h w - 1) a1.swap).1
            have fk2b := (flipK_spec (y0 + h - 1, x0 + r3h w - 1) b1.swap).1
            unfold case3 h3j1v h3j2v h3j1u h3j2u Box.T Box.loy Box.hiy Box.lox Box.hix
            simp only [List.map_append, List.map_map, fk1, fk2]
            have hpiece : ∀ (bx by' bw bh : ℕ) (p q : Cell),
                Inv1 ⟨by', bx, bh, bw⟩ p.swap q.swap → bw + bh ≤ n → bw + bh ≤ m →
                List.map (Prod.swap ∘ Prod.swap)
                  (solve n ⟨by' + ox, bx + oy, bh, bw⟩ (tr (oy, ox) p).swap (tr (oy, ox) q).swap) =
                List.map (tr (ox, oy) ∘ (Prod.swap ∘ Prod.swap)) (solve m ⟨by', bx, bh, bw⟩ p.swap q.swap) := by
              intro bx by' bw bh p q hi' hn' hm'
              have e := solve_shift_fuel n m ox oy ⟨by', bx, bh, bw⟩ p.swap q.swap hi' (by dsimp only; omega) (by dsimp only; omega)
              simp only [boxShift] at e
              have ep : (tr (oy, ox) p).swap = tr (ox, oy) p.swap := rfl
              have eq' : (tr (oy, ox) q).swap = tr (ox, oy) q.swap := rfl
              rw [ep, eq', e, List.map_map]
              refine List.map_congr_left fun z _ => ?_
              simp [Function.comp_apply]
            have e1 : (y0 + oy + flipK (y0, x0 + r3h w - 1) a1.swap, x0 + ox + r3h w - 1) =
                tr (oy, ox) (y0 + flipK (y0, x0 + r3h w - 1) a1.swap, x0 + r3h w - 1) := by
              simp only [tr, Prod.mk.injEq]; constructor <;> omega
            have e2 : (y0 + oy + flipK (y0, x0 + r3h w - 1) a1.swap, x0 + ox + r3h w) =
                tr (oy, ox) (y0 + flipK (y0, x0 + r3h w - 1) a1.swap, x0 + r3h w) := by
              simp only [tr, Prod.mk.injEq]; constructor <;> omega
            have e3 : (y0 + oy + h - 1 - flipK (y0 + h - 1, x0 + r3h w - 1) b1.swap, x0 + ox + r3h w) =
                tr (oy, ox) (y0 + h - 1 - flipK (y0 + h - 1, x0 + r3h w - 1) b1.swap, x0 + r3h w) := by
              simp only [tr, Prod.mk.injEq]; constructor <;> omega
            have e4 : (y0 + oy + h - 1 - flipK (y0 + h - 1, x0 + r3h w - 1) b1.swap, x0 + ox + r3h w - 1) =
                tr (oy, ox) (y0 + h - 1 - flipK (y0 + h - 1, x0 + r3h w - 1) b1.swap, x0 + r3h w - 1) := by
              simp only [tr, Prod.mk.injEq]; constructor <;> omega
            rw [hswap_tr a1, hswap_tr b1, e1, e2, e3, e4]
            have p1 := hpiece y0 x0 (h / 2) (r3h w) a1.swap (y0 + flipK (y0, x0 + r3h w - 1) a1.swap, x0 + r3h w - 1)
              (by simpa [Box.T, Box.loy, Box.lox] using h1.transpose) (by omega) (by omega)
            have p2 := hpiece y0 (x0 + r3h w) h (w - r3h w)
              (y0 + flipK (y0, x0 + r3h w - 1) a1.swap, x0 + r3h w)
              (y0 + h - 1 - flipK (y0 + h - 1, x0 + r3h w - 1) b1.swap, x0 + r3h w)
              (by simpa [Box.T, Box.hiy] using h2.transpose) (by omega) (by omega)
            have p3 := hpiece (y0 + h / 2) x0 (h - h / 2) (r3h w)
              (y0 + h - 1 - flipK (y0 + h - 1, x0 + r3h w - 1) b1.swap, x0 + r3h w - 1) b1.swap
              (by simpa [Box.T, Box.loy, Box.hix] using h3.transpose) (by omega) (by omega)
            have eb2 : x0 + ox + r3h w = x0 + r3h w + ox := by omega
            have eb3 : y0 + oy + h / 2 = y0 + h / 2 + oy := by omega
            rw [eb2, eb3]
            have p1' : solve n ⟨x0 + ox, y0 + oy, r3h w, h / 2⟩ (tr (oy, ox) a1.swap).swap
                (tr (oy, ox) (y0 + flipK (y0, x0 + r3h w - 1) a1.swap, x0 + r3h w - 1)).swap =
                (solve m ⟨x0, y0, r3h w, h / 2⟩ a1.swap.swap
                  (y0 + flipK (y0, x0 + r3h w - 1) a1.swap, x0 + r3h w - 1).swap).map (tr (ox, oy)) := by
              simpa [Function.comp_apply] using p1
            have p2' : solve n ⟨x0 + r3h w + ox, y0 + oy, w - r3h w, h⟩
                (tr (oy, ox) (y0 + flipK (y0, x0 + r3h w - 1) a1.swap, x0 + r3h w)).swap
                (tr (oy, ox) (y0 + h - 1 - flipK (y0 + h - 1, x0 + r3h w - 1) b1.swap, x0 + r3h w)).swap =
                (solve m ⟨x0 + r3h w, y0, w - r3h w, h⟩
                  (y0 + flipK (y0, x0 + r3h w - 1) a1.swap, x0 + r3h w).swap
                  (y0 + h - 1 - flipK (y0 + h - 1, x0 + r3h w - 1) b1.swap, x0 + r3h w).swap).map (tr (ox, oy)) := by
              simpa [Function.comp_apply] using p2
            have p3' : solve n ⟨x0 + ox, y0 + h / 2 + oy, r3h w, h - h / 2⟩
                (tr (oy, ox) (y0 + h - 1 - flipK (y0 + h - 1, x0 + r3h w - 1) b1.swap, x0 + r3h w - 1)).swap
                (tr (oy, ox) b1.swap).swap =
                (solve m ⟨x0, y0 + h / 2, r3h w, h - h / 2⟩
                  (y0 + h - 1 - flipK (y0 + h - 1, x0 + r3h w - 1) b1.swap, x0 + r3h w - 1).swap
                  b1.swap.swap).map (tr (ox, oy)) := by
              simpa [Function.comp_apply] using p3
            simpa [Function.comp_apply] using congrArg₂ List.append (congrArg₂ List.append p1' p2') p3'
          · simp only [h3t, ↓reduceIte]
            by_cases hok : Ok2a w h
            · simp only [hok, ↓reduceIte]
              -- case2a
              have hr := (r2a_spec w h).1
              have ha0 : NearC ⟨x0, y0, w, h⟩ (false, false) a1 := by
                cases kax <;> cases kay <;> simp only [Bool.cond_false, Bool.cond_true] at had <;>
                  first | exact ha1 | omega
              have hb0 : NearC ⟨x0, y0, w, h⟩ (false, true) b1 := by
                cases kax <;> cases kay <;> cases kbx <;> cases kby <;>
                  simp only [Bool.cond_false, Bool.cond_true] at had hbd <;>
                  first | exact absurd rfl hne1 | exact hb1 | omega
              have hlo := c2a_lo ⟨s1, s2, s3, s4⟩ hhw hw12 (r2a_spec w h) hok (flipK_spec (x0 + w - 1, y0 + r2a w h - 1) a1) ha0
              have hhi := c2a_hi ⟨s1, s2, s3, s4⟩ hhw hw12 (r2a_spec w h) hok (flipK_spec (x0 + w - 1, y0 + r2a w h - 1) a1) hc1 hb0
              have fk : flipK (x0 + ox + w - 1, y0 + oy + r2a w h - 1) (tr (ox, oy) a1) =
                  flipK (x0 + w - 1, y0 + r2a w h - 1) a1 := by
                have := flipK_tr (ox, oy) (x0 + w - 1, y0 + r2a w h - 1) a1
                simpa [tr, show x0 + w - 1 + ox = x0 + ox + w - 1 by omega,
                  show y0 + r2a w h - 1 + oy = y0 + oy + r2a w h - 1 by omega] using this
              have fkb := (flipK_spec (x0 + w - 1, y0 + r2a w h - 1) a1).1
              unfold case2a j2v j2u Box.loy Box.hiy
              simp only [List.map_append, fk]
              have e1 : (x0 + ox + w - 1 - flipK (x0 + w - 1, y0 + r2a w h - 1) a1, y0 + oy + r2a w h - 1) =
                  tr (ox, oy) (x0 + w - 1 - flipK (x0 + w - 1, y0 + r2a w h - 1) a1, y0 + r2a w h - 1) := by
                simp only [tr, Prod.mk.injEq]; constructor <;> omega
              have e2 : (x0 + ox + w - 1 - flipK (x0 + w - 1, y0 + r2a w h - 1) a1, y0 + oy + r2a w h) =
                  tr (ox, oy) (x0 + w - 1 - flipK (x0 + w - 1, y0 + r2a w h - 1) a1, y0 + r2a w h) := by
                simp only [tr, Prod.mk.injEq]; constructor <;> omega
              have eb2 : (⟨x0 + ox, y0 + oy + r2a w h, w, h - r2a w h⟩ : Box) =
                  boxShift ox oy ⟨x0, y0 + r2a w h, w, h - r2a w h⟩ := by
                simp only [boxShift, Box.mk.injEq, and_true, true_and]; omega
              rw [e1, e2, eb2]
              have s1 := solve_shift_fuel n m ox oy ⟨x0, y0, w, r2a w h⟩ a1
                (x0 + w - 1 - flipK (x0 + w - 1, y0 + r2a w h - 1) a1, y0 + r2a w h - 1) hlo
                (by dsimp only; omega) (by dsimp only; omega)
              have s2 := solve_shift_fuel n m ox oy ⟨x0, y0 + r2a w h, w, h - r2a w h⟩
                (x0 + w - 1 - flipK (x0 + w - 1, y0 + r2a w h - 1) a1, y0 + r2a w h) b1 hhi
                (by dsimp only; omega) (by dsimp only; omega)
              simp only [boxShift] at s1
              rw [s1, s2]
            · simp only [hok, ↓reduceIte]
              -- case2b
              have hcs := cs2b_spec w h
              have ha0 : NearC ⟨x0, y0, w, h⟩ (false, false) a1 := by
                cases kax <;> cases kay <;> simp only [Bool.cond_false, Bool.cond_true] at had <;>
                  first | exact ha1 | omega
              have hb0 : NearC ⟨x0, y0, w, h⟩ (false, true) b1 := by
                cases kax <;> cases kay <;> cases kbx <;> cases kby <;>
                  simp only [Bool.cond_false, Bool.cond_true] at had hbd <;>
                  first | exact absurd rfl hne1 | exact hb1 | omega
              have hrest := c2b_rest ⟨s1, s2, s3, s4⟩ hhw hw12 hcs (flipK_spec (x0 + cs2b w h - 1, y0) a1)
                (flipK_spec (x0 + cs2b w h - 1, y0 + h - 1) b1) hc1
              have fk1 : flipK (x0 + ox + cs2b w h - 1, y0 + oy) (tr (ox, oy) a1) =
                  flipK (x0 + cs2b w h - 1, y0) a1 := by
                have := flipK_tr (ox, oy) (x0 + cs2b w h - 1, y0) a1
                simpa [tr, show x0 + cs2b w h - 1 + ox = x0 + ox + cs2b w h - 1 by omega] using this
              have fk2 : flipK (x0 + ox + cs2b w h - 1, y0 + oy + h - 1) (tr (ox, oy) b1) =
                  flipK (x0 + cs2b w h - 1, y0 + h - 1) b1 := by
                have := flipK_tr (ox, oy) (x0 + cs2b w h - 1, y0 + h - 1) b1
                simpa [tr, show x0 + cs2b w h - 1 + ox = x0 + ox + cs2b w h - 1 by omega,
                  show y0 + h - 1 + oy = y0 + oy + h - 1 by omega] using this
              have fk2b := (flipK_spec (x0 + cs2b w h - 1, y0 + h - 1) b1).1
              unfold case2b ujR1 ujR2 ujS1 ujS2 Box.lox Box.hix Box.loy Box.hiy
              split_ifs with hl
              · simp only [List.map_append, fk1, fk2]
                have es0 := sPath_shift ox oy ⟨x0, y0, w, h⟩ a1 b1 0
                have es1 := sPath_shift ox oy ⟨x0, y0, w, h⟩ a1 b1 1
                simp only [boxShift] at es0 es1
                rw [es0, es1]
                have e1 : (x0 + ox + cs2b w h, y0 + oy + flipK (x0 + cs2b w h - 1, y0) a1) =
                    tr (ox, oy) (x0 + cs2b w h, y0 + flipK (x0 + cs2b w h - 1, y0) a1) := by
                  simp only [tr, Prod.mk.injEq]; constructor <;> omega
                have e2 : (x0 + ox + cs2b w h, y0 + oy + h - 1 - flipK (x0 + cs2b w h - 1, y0 + h - 1) b1) =
                    tr (ox, oy) (x0 + cs2b w h, y0 + h - 1 - flipK (x0 + cs2b w h - 1, y0 + h - 1) b1) := by
                  simp only [tr, Prod.mk.injEq]; constructor <;> omega
                have ebR : (⟨x0 + ox + cs2b w h, y0 + oy, w - cs2b w h, h⟩ : Box) =
                    boxShift ox oy ⟨x0 + cs2b w h, y0, w - cs2b w h, h⟩ := by
                  simp only [boxShift, Box.mk.injEq, and_true]; omega
                rw [e1, e2, ebR]
                rw [solve_shift_fuel n m ox oy ⟨x0 + cs2b w h, y0, w - cs2b w h, h⟩ _ _ hrest
                  (by dsimp only; omega) (by dsimp only; omega)]
              · have hlo := c2b_lo ⟨s1, s2, s3, s4⟩ hhw hw12 hcs hl (flipK_spec (x0 + cs2b w h - 1, y0) a1) ha0
                have hhi := c2b_hi ⟨s1, s2, s3, s4⟩ hhw hw12 hcs hl (flipK_spec (x0 + cs2b w h - 1, y0 + h - 1) b1) hb0
                simp only [List.map_append, fk1, fk2]
                have e1 : (x0 + ox + cs2b w h - 1, y0 + oy + flipK (x0 + cs2b w h - 1, y0) a1) =
                    tr (ox, oy) (x0 + cs2b w h - 1, y0 + flipK (x0 + cs2b w h - 1, y0) a1) := by
                  simp only [tr, Prod.mk.injEq]; constructor <;> omega
                have e2 : (x0 + ox + cs2b w h, y0 + oy + flipK (x0 + cs2b w h - 1, y0) a1) =
                    tr (ox, oy) (x0 + cs2b w h, y0 + flipK (x0 + cs2b w h - 1, y0) a1) := by
                  simp only [tr, Prod.mk.injEq]; constructor <;> omega
                have e3 : (x0 + ox + cs2b w h, y0 + oy + h - 1 - flipK (x0 + cs2b w h - 1, y0 + h - 1) b1) =
                    tr (ox, oy) (x0 + cs2b w h, y0 + h - 1 - flipK (x0 + cs2b w h - 1, y0 + h - 1) b1) := by
                  simp only [tr, Prod.mk.injEq]; constructor <;> omega
                have e4 : (x0 + ox + cs2b w h - 1, y0 + oy + h - 1 - flipK (x0 + cs2b w h - 1, y0 + h - 1) b1) =
                    tr (ox, oy) (x0 + cs2b w h - 1, y0 + h - 1 - flipK (x0 + cs2b w h - 1, y0 + h - 1) b1) := by
                  simp only [tr, Prod.mk.injEq]; constructor <;> omega
                have ebR : (⟨x0 + ox + cs2b w h, y0 + oy, w - cs2b w h, h⟩ : Box) =
                    boxShift ox oy ⟨x0 + cs2b w h, y0, w - cs2b w h, h⟩ := by
                  simp only [boxShift, Box.mk.injEq, and_true]; omega
                have ebH : (⟨x0 + ox, y0 + oy + h / 2, cs2b w h, h - h / 2⟩ : Box) =
                    boxShift ox oy ⟨x0, y0 + h / 2, cs2b w h, h - h / 2⟩ := by
                  simp only [boxShift, Box.mk.injEq, and_true, true_and]; omega
                rw [e1, e2, e3, e4, ebR, ebH]
                have s1 := solve_shift_fuel n m ox oy ⟨x0, y0, cs2b w h, h / 2⟩ a1 _ hlo
                  (by dsimp only; omega) (by dsimp only; omega)
                have s2 := solve_shift_fuel n m ox oy ⟨x0 + cs2b w h, y0, w - cs2b w h, h⟩ _ _ hrest
                  (by dsimp only; omega) (by dsimp only; omega)
                have s3 := solve_shift_fuel n m ox oy ⟨x0, y0 + h / 2, cs2b w h, h - h / 2⟩ _ b1 hhi
                  (by dsimp only; omega) (by dsimp only; omega)
                simp only [boxShift] at s1
                rw [s1, s2, s3]
        · simp only [hb1', ↓reduceIte]
          by_cases htop : y0 + h ≤ a1.2 + 2 ∧ y0 + h ≤ b1.2 + 2
          · simp only [htop, and_self, ↓reduceIte]
            -- top mirror stepB
            have hinvY : Inv1 ⟨x0, y0, w, h⟩ ((⟨x0, y0, w, h⟩ : Box).reflY a1)
                ((⟨x0, y0, w, h⟩ : Box).reflY b1) :=
              Inv1.mirrorY ⟨⟨s1, s2, s3, s4⟩, hc1, (kax, kay), (kbx, kby), hne1, ha1, hb1⟩
            have eaY := reflY_shift (ox := ox) (oy := oy) ha1.1
            have ebY := reflY_shift (ox := ox) (oy := oy) hb1.1
            simp only [boxShift] at eaY ebY
            rw [eaY, ebY]
            have hsb : stepB (solve n) (boxShift ox oy ⟨x0, y0, w, h⟩)
                (tr (ox, oy) ((⟨x0, y0, w, h⟩ : Box).reflY a1))
                (tr (ox, oy) ((⟨x0, y0, w, h⟩ : Box).reflY b1)) =
                (stepB (solve m) ⟨x0, y0, w, h⟩ ((⟨x0, y0, w, h⟩ : Box).reflY a1)
                  ((⟨x0, y0, w, h⟩ : Box).reflY b1)).map (tr (ox, oy)) := by
              cases kax <;> cases kbx <;> simp only [Bool.cond_false, Bool.cond_true] at had hbd
              · omega
              · have haY : NearC ⟨x0, y0, w, h⟩ (false, !kay) ((⟨x0, y0, w, h⟩ : Box).reflY a1) := by
                  refine ⟨by simp [Box.mem, Box.reflY]; omega, ?_⟩
                  cases kay <;> simp only [cond, Box.reflY, Bool.not_false, Bool.not_true] at had ⊢ <;> omega
                have hbY : NearC ⟨x0, y0, w, h⟩ (true, !kby) ((⟨x0, y0, w, h⟩ : Box).reflY b1) := by
                  refine ⟨by simp [Box.mem, Box.reflY]; omega, ?_⟩
                  cases kby <;> simp only [cond, Box.reflY, Bool.not_false, Bool.not_true] at hbd ⊢ <;> omega
                exact hstepB _ _ (!kay) (!kby) hw12 hinvY.2.1 haY hbY
              · omega
              · omega
            simp only [boxShift] at hsb
            rw [hsb, List.map_map, List.map_map]
            have hcovY : Cover ⟨x0, y0, w, h⟩ [((⟨x0, y0, w, h⟩ : Box).reflY a1, (⟨x0, y0, w, h⟩ : Box).reflY b1)]
                [stepB (solve m) ⟨x0, y0, w, h⟩ ((⟨x0, y0, w, h⟩ : Box).reflY a1) ((⟨x0, y0, w, h⟩ : Box).reflY b1)] := by
              cases kax <;> cases kbx <;> simp only [Bool.cond_false, Bool.cond_true] at had hbd
              · omega
              · have haY : NearC ⟨x0, y0, w, h⟩ (false, !kay) ((⟨x0, y0, w, h⟩ : Box).reflY a1) := by
                  refine ⟨by simp [Box.mem, Box.reflY]; omega, ?_⟩
                  cases kay <;> simp only [cond, Box.reflY, Bool.not_false, Bool.not_true] at had ⊢ <;> omega
                have hbY : NearC ⟨x0, y0, w, h⟩ (true, !kby) ((⟨x0, y0, w, h⟩ : Box).reflY b1) := by
                  refine ⟨by simp [Box.mem, Box.reflY]; omega, ?_⟩
                  cases kby <;> simp only [cond, Box.reflY, Bool.not_false, Bool.not_true] at hbd ⊢ <;> omega
                exact stepB_cover (fun B' a' b' hi' hlt => solve_cover m B' a' b' hi' (by dsimp only at hlt; omega))
                  ⟨s1, s2, s3, s4⟩ hhw hw12 hinvY.2.1 haY hbY
              · omega
              · omega
            refine List.map_congr_left fun p hp => ?_
            have hpm := (hcovY.2.2 p).1 (by simpa using hp)
            simpa [Function.comp_apply, boxShift] using reflY_shift (ox := ox) (oy := oy) hpm
          · simp only [htop, ↓reduceIte]
            -- direct stepB
            cases kax <;> cases kbx <;> simp only [Bool.cond_false, Bool.cond_true] at had hbd <;>
            first
            | exact hstepB a1 b1 kay kby hw12 hc1 ha1 hb1
            | omega
      have hstepS : ∀ (a1 b1 : Cell), Inv1 B a1 b1 → 12 ≤ B.w →
          ¬ (B.x0 + 1 < a1.1 ∧ B.x0 + 1 < b1.1) →
          stepS (solve n) (boxShift ox oy B) (tr (ox, oy) a1) (tr (ox, oy) b1) =
            (stepS (solve m) B a1 b1).map (tr (ox, oy)) := by
        intro a1 b1 hi1 hw12 hnr
        unfold stepS
        have hfc : First (boxShift ox oy B) (tr (ox, oy) a1) (tr (ox, oy) b1) ↔ First B a1 b1 := by
          unfold First boxShift tr; simp only; omega
        simp only [hfc]
        split_ifs with hf
        · exact hstepF a1 b1 hi1 hw12 hf
        · have hf' : First B b1 a1 := by
            obtain ⟨hs1, -, ⟨kax, kay⟩, ⟨kbx, kby⟩, hne1, ⟨ham, had⟩, ⟨hbm, hbd⟩⟩ := hi1
            have s2 := hs1.2.1; unfold Box.mem at ham hbm; unfold First at hf ⊢
            cases kax <;> cases kay <;> cases kbx <;> cases kby <;>
              simp only [Bool.cond_false, Bool.cond_true] at had hbd <;>
              first | exact absurd rfl hne1 | omega
          rw [hstepF b1 a1 hi1.symm hw12 hf', List.map_reverse]
      unfold core
      have hrc : (B.x0 + ox + 1 < (tr (ox, oy) a).1 ∧ B.x0 + ox + 1 < (tr (ox, oy) b).1) ↔
          (B.x0 + 1 < a.1 ∧ B.x0 + 1 < b.1) := by unfold tr; simp only; omega
      simp only [boxShift, hrc]
      split_ifs with hw hr
      · exact leafPath_shift ox oy B a b
      · obtain ⟨-, -, ⟨kax, kay⟩, -, -, ⟨ham, had⟩, ⟨hbm, -⟩⟩ := id hi
        have hnr : ¬ (B.x0 + 1 < (B.refl a).1 ∧ B.x0 + 1 < (B.refl b).1) := by
          have ham' := ham; unfold Box.mem at ham'; unfold Box.refl; dsimp only
          cases kax <;> simp only [Bool.cond_false, Bool.cond_true] at had <;> omega
        have ea := refl_shift (ox := ox) (oy := oy) ham
        have eb := refl_shift (ox := ox) (oy := oy) hbm
        simp only [boxShift] at ea eb
        rw [ea, eb]
        have hs' := hstepS (B.refl a) (B.refl b) hi.mirror (by omega) hnr
        simp only [boxShift] at hs'
        rw [hs', List.map_map, List.map_map]
        have hcov := stepS_cover (fun B' a' b' hi' hlt => solve_cover m B' a' b' hi' (by omega))
          hi.mirror hhw (by omega) hnr
        refine List.map_congr_left fun p hp => ?_
        have hpm := (hcov.2.2 p).1 (by simpa using hp)
        simpa [Function.comp_apply, boxShift] using refl_shift (ox := ox) (oy := oy) hpm
      · exact hstepS a b hi (by omega) hr
    unfold solve
    by_cases hhw : B.h ≤ B.w
    · have hhw' : (boxShift ox oy B).h ≤ (boxShift ox oy B).w := hhw
      simp only [hhw, hhw', ↓reduceIte]
      exact hcore ox oy B a b hi hhw hn hm
    · have hhw' : ¬ (boxShift ox oy B).h ≤ (boxShift ox oy B).w := hhw
      simp only [hhw, hhw', ↓reduceIte]
      have hcT := hcore oy ox B.T a.swap b.swap hi.transpose (by simp [Box.T]; omega)
        (by simp [Box.T]; omega) (by simp [Box.T]; omega)
      have eT : (boxShift ox oy B).T = boxShift oy ox B.T := rfl
      have ea : (tr (ox, oy) a).swap = tr (oy, ox) a.swap := rfl
      have eb : (tr (ox, oy) b).swap = tr (oy, ox) b.swap := rfl
      rw [eT, ea, eb, hcT, List.map_map, List.map_map]
      refine List.map_congr_left fun p _ => rfl

theorem solve_eq_stPath_origin {n : ℕ} {B : Box} {a b : Cell} (hi : Inv1 B a b)
    (hn : B.w + B.h ≤ n) :
    solve n B a b = (stPath ⟨0, 0, B.w, B.h⟩ (toO B a) (toO B b)).map (tr (B.x0, B.y0)) := by
  have hi0 : Inv1 ⟨0, 0, B.w, B.h⟩ (toO B a) (toO B b) := hi.toOrigin
  obtain ⟨-, -, -, -, -, ⟨ha, -⟩, ⟨hb, -⟩⟩ := hi
  have e := solve_shift_fuel n (B.w + B.h) B.x0 B.y0 ⟨0, 0, B.w, B.h⟩ (toO B a) (toO B b) hi0
    (by dsimp only; omega) (by dsimp only; omega)
  have eB : boxShift B.x0 B.y0 ⟨0, 0, B.w, B.h⟩ = B := by
    cases B; simp [boxShift]
  rw [eB, tr_toO ha, tr_toO hb] at e
  exact e

/-! ## Dilation of the corner construction -/

/-- `go` gives paths with `DilInv` on every corner job of a box smaller than `B`. -/
def RecDil (go : Box → Cell → Cell → List Cell) (B : Box) : Prop :=
  ∀ B' a' b', Inv1 B' a' b' → B'.w + B'.h < B.w + B.h → DilInv (go B' a' b')

/-- `go` agrees with `stPath` shifted from the origin on smaller corner jobs. -/
def RecOrigin (go : Box → Cell → Cell → List Cell) (B : Box) : Prop :=
  ∀ B' a' b', Inv1 B' a' b' → B'.w + B'.h < B.w + B.h →
    go B' a' b' = (stPath ⟨0, 0, B'.w, B'.h⟩ (toO B' a') (toO B' b')).map (tr (B'.x0, B'.y0))

theorem case1_dil {go : Box → Cell → Cell → List Cell} {B : Box} {a b : Cell} {ay by' : Bool}
    (hrec : RecOK go B) (hdil : RecDil go B) (hs : ShapeOK B) (hhw : B.h ≤ B.w)
    (h12 : 12 ≤ B.w) (hc : Compat B a b) (ha : NearC B (false, ay) a)
    (hb : NearC B (true, by') b) : DilInv (case1 go B a b) := by
  obtain ⟨x0, y0, w, h⟩ := B
  obtain ⟨s1, s2, s3, s4⟩ := hs
  dsimp only at hhw h12 s1 s2 s3 s4
  have hcov := case1_cover hrec ⟨s1, s2, s3, s4⟩ hhw h12 hc ha hb
  unfold case1 j1v j1u at hcov ⊢
  dsimp only [Box.lox, Box.hix] at hcov ⊢
  have hcs := (cut1_spec w h).1
  have hlo := c1_lo ⟨s1, s2, s3, s4⟩ hhw h12 (cut1_spec w h) (flipK_spec (x0 + cut1 w h - 1, y0) a) ha
  have hhi := c1_hi ⟨s1, s2, s3, s4⟩ hhw h12 (cut1_spec w h) (flipK_spec (x0 + cut1 w h - 1, y0) a) hc hb
  have cl := hrec _ _ _ hlo (by dsimp only; omega)
  have ch := hrec _ _ _ hhi (by dsimp only; omega)
  have ll := cover_length cl
  have lh := cover_length ch
  dsimp only at ll lh
  have hmem : ∀ p ∈ go ⟨x0, y0, cut1 w h, h⟩ a (x0 + cut1 w h - 1, y0 + flipK (x0 + cut1 w h - 1, y0) a) ++
      go ⟨x0 + cut1 w h, y0, w - cut1 w h, h⟩ (x0 + cut1 w h, y0 + flipK (x0 + cut1 w h - 1, y0) a) b,
      (⟨x0, y0, w, h⟩ : Box).mem p := fun p hp => (hcov.2.2 p).1 (by simpa using hp)
  have hbox : ∀ x y, (⟨x0, y0, w, h⟩ : Box).mem x → (⟨x0, y0, w, h⟩ : Box).mem y →
      3 * d2sq x y ≤ 10 * (w * h) := fun x y hx hy =>
    (Nat.mul_le_mul_left 3 (d2sq_box_wh hx hy)).trans (euclid_sq_le_ten_thirds s3 s4)
  refine dil_join2_box (hdil _ _ _ hlo (by dsimp only; omega)) (hdil _ _ _ hhi (by dsimp only; omega))
    hcov.path.2.2 cl.path.2.1 ch.path.1 (by unfold Adj; dsimp only; omega) ?_ ?_
  · intro x hx y hy
    have h1 := hbox x y (hmem x hx) (hmem y hy)
    have h2 : w * h ≤ 3 * (cut1 w h * h) := by
      rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right h (by omega)
    rw [ll]; omega
  · intro x hx y hy
    have h1 := hbox x y (hmem x hx) (hmem y hy)
    have h2 : w * h ≤ 3 * ((w - cut1 w h) * h) := by
      rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right h (by omega)
    rw [lh]; omega

theorem case2a_dil {go : Box → Cell → Cell → List Cell} {B : Box} {a b : Cell}
    (hrec : RecOK go B) (hdil : RecDil go B) (hs : ShapeOK B) (hhw : B.h ≤ B.w)
    (h12 : 12 ≤ B.w) (hok : Ok2a B.w B.h) (hc : Compat B a b) (ha : NearC B (false, false) a)
    (hb : NearC B (false, true) b) : DilInv (case2a go B a b) := by
  obtain ⟨x0, y0, w, h⟩ := B
  obtain ⟨s1, s2, s3, s4⟩ := hs
  dsimp only at hhw h12 hok s1 s2 s3 s4
  have hok' := hok; unfold Ok2a at hok'
  have hcov := case2a_cover hrec ⟨s1, s2, s3, s4⟩ hhw h12 hok hc ha hb
  unfold case2a j2v j2u at hcov ⊢
  dsimp only [Box.loy, Box.hiy] at hcov ⊢
  have hr := (r2a_spec w h).1
  have hlo := c2a_lo ⟨s1, s2, s3, s4⟩ hhw h12 (r2a_spec w h) hok
    (flipK_spec (x0 + w - 1, y0 + r2a w h - 1) a) ha
  have hhi := c2a_hi ⟨s1, s2, s3, s4⟩ hhw h12 (r2a_spec w h) hok
    (flipK_spec (x0 + w - 1, y0 + r2a w h - 1) a) hc hb
  have cl := hrec _ _ _ hlo (by dsimp only; omega)
  have ch := hrec _ _ _ hhi (by dsimp only; omega)
  have ll := cover_length cl
  have lh := cover_length ch
  dsimp only at ll lh
  have hmem : ∀ p ∈ go ⟨x0, y0, w, r2a w h⟩ a (x0 + w - 1 - flipK (x0 + w - 1, y0 + r2a w h - 1) a, y0 + r2a w h - 1) ++
      go ⟨x0, y0 + r2a w h, w, h - r2a w h⟩ (x0 + w - 1 - flipK (x0 + w - 1, y0 + r2a w h - 1) a, y0 + r2a w h) b,
      (⟨x0, y0, w, h⟩ : Box).mem p := fun p hp => (hcov.2.2 p).1 (by simpa using hp)
  have hbox : ∀ x y, (⟨x0, y0, w, h⟩ : Box).mem x → (⟨x0, y0, w, h⟩ : Box).mem y →
      3 * d2sq x y ≤ 10 * (w * h) := fun x y hx hy =>
    (Nat.mul_le_mul_left 3 (d2sq_box_wh hx hy)).trans (euclid_sq_le_ten_thirds s3 s4)
  refine dil_join2_box (hdil _ _ _ hlo (by dsimp only; omega)) (hdil _ _ _ hhi (by dsimp only; omega))
    hcov.path.2.2 cl.path.2.1 ch.path.1 (by unfold Adj; dsimp only; omega) ?_ ?_
  · intro x hx y hy
    have h1 := hbox x y (hmem x hx) (hmem y hy)
    have h2 : w * h ≤ 3 * (w * r2a w h) := by
      rw [Nat.mul_left_comm]; exact Nat.mul_le_mul_left w (by omega)
    rw [ll]; omega
  · intro x hx y hy
    have h1 := hbox x y (hmem x hx) (hmem y hy)
    have h2 : w * h ≤ 3 * (w * (h - r2a w h)) := by
      rw [Nat.mul_left_comm]; exact Nat.mul_le_mul_left w (by omega)
    rw [lh]; omega

theorem case3_dil {go : Box → Cell → Cell → List Cell} {B : Box} {a b : Cell}
    (hrec : RecOK go B) (hdil : RecDil go B) (hw8 : 8 ≤ B.w) (hh8 : 8 ≤ B.h)
    (ha1 : 2 * B.w ≤ 3 * B.h) (ha2 : 2 * B.h ≤ 3 * B.w)
    (hc : Compat B a b) (ha : NearC B (false, false) a) (hb : NearC B (true, false) b) :
    DilInv (case3 go B a b) := by
  obtain ⟨x0, y0, w, h⟩ := B
  dsimp only at hw8 hh8 ha1 ha2
  have hcov := case3_cover hrec hw8 hh8 ha1 ha2 hc ha hb
  have hr := r3h_spec h
  have h1 := c3_b1 hw8 hh8 ha1 ha2 hr (flipK_spec _ a) ha
  have h2 := c3_b2 hw8 hh8 ha1 ha2 hr (flipK_spec _ a) (flipK_spec _ b) hc
  have h3 := c3_b3 hw8 hh8 ha1 ha2 hr (flipK_spec _ b) hb
  have c1 := hrec _ _ _ h1 (by dsimp only; omega)
  have c2 := hrec _ _ _ h2 (by dsimp only; omega)
  have c3 := hrec _ _ _ h3 (by dsimp only; omega)
  have d1i := hdil _ _ _ h1 (by dsimp only; omega)
  have d2i := hdil _ _ _ h2 (by dsimp only; omega)
  have d3i := hdil _ _ _ h3 (by dsimp only; omega)
  have l1 := cover_length c1
  have l2 := cover_length c2
  have l3 := cover_length c3
  dsimp only at l1 l2 l3
  unfold case3 h3j1v h3j2v h3j1u h3j2u at hcov ⊢
  dsimp only [Box.loy, Box.hiy, Box.lox, Box.hix] at hcov ⊢
  generalize r3h h = r at *
  generalize flipK (x0, y0 + r - 1) a = k1 at *
  generalize flipK (x0 + w - 1, y0 + r - 1) b = k2 at *
  generalize go ⟨x0, y0, w / 2, r⟩ a (x0 + k1, y0 + r - 1) = P1 at *
  generalize go ⟨x0, y0 + r, w, h - r⟩ (x0 + k1, y0 + r) (x0 + w - 1 - k2, y0 + r) = P2 at *
  generalize go ⟨x0 + w / 2, y0, w - w / 2, r⟩ (x0 + w - 1 - k2, y0 + r - 1) b = P3 at *
  obtain ⟨hre, hr1, hr2⟩ := hr
  have hmem : ∀ p ∈ P1 ++ P2 ++ P3, (⟨x0, y0, w, h⟩ : Box).mem p :=
    fun p hp => (hcov.2.2 p).1 (by simpa using hp)
  have hbox : ∀ x y, (⟨x0, y0, w, h⟩ : Box).mem x → (⟨x0, y0, w, h⟩ : Box).mem y →
      6 * d2sq x y ≤ 13 * (w * h) := fun x y hx hy =>
    (Nat.mul_le_mul_left 6 (d2sq_box_wh hx hy)).trans (euclid_sq_le_13_6 ha1 ha2)
  have hp1 : 13 * (w * h) ≤ 90 * ((w / 2) * r) := by
    have hwh : 16 * (w * h) ≤ 99 * ((w / 2) * r) := by
      calc 16 * (w * h) = (4 * w) * (4 * h) := by ring
        _ ≤ (9 * (w / 2)) * (11 * r) := Nat.mul_le_mul (by omega) (by omega)
        _ = 99 * ((w / 2) * r) := by ring
    omega
  have hp3 : 13 * (w * h) ≤ 90 * ((w - w / 2) * r) := by
    have : (w / 2) * r ≤ (w - w / 2) * r := Nat.mul_le_mul_right r (by omega)
    omega
  have hp2 : w * h ≤ 2 * (w * (h - r)) := by
    rw [Nat.mul_left_comm]; exact Nat.mul_le_mul_left w (by omega)
  refine dil_join3_box d1i d2i d3i hcov.path.2.2 c1.path.2.1 c2.path.1
    (by unfold Adj; dsimp only; omega) c2.path.2.1 c3.path.1
    (by unfold Adj; dsimp only; omega) ?_ ?_ ?_
  · intro x hx y hy
    have := hbox x y (hmem x hx) (hmem y hy); rw [l1]; omega
  · intro x hx y hy
    have := hbox x y (hmem x hx) (hmem y hy); rw [l3]; omega
  · intro x hx y hy
    have := hbox x y (hmem x hx) (hmem y hy); rw [l2]; omega

theorem case2b_dil {go : Box → Cell → Cell → List Cell} {B : Box} {a b : Cell}
    (hrec : RecOK go B) (hdil : RecDil go B) (horig : RecOrigin go B) (hs : ShapeOK B)
    (hhw : B.h ≤ B.w) (h12 : 12 ≤ B.w) (hn3 : ¬ 2 * B.w ≤ 3 * B.h) (hn2a : ¬ Ok2a B.w B.h)
    (hc : Compat B a b) (ha : NearC B (false, false) a) (hb : NearC B (false, true) b) :
    DilInv (case2b go B a b) := by
  obtain ⟨x0, y0, w, h⟩ := B
  obtain ⟨s1, s2, s3, s4⟩ := hs
  dsimp only at hhw h12 hn3 hn2a s1 s2 s3 s4
  have hcov := case2b_cover hrec ⟨s1, s2, s3, s4⟩ hhw h12 hc ha hb
  have hcs := cs2b_spec w h
  have hrest := c2b_rest ⟨s1, s2, s3, s4⟩ hhw h12 hcs (flipK_spec (x0 + cs2b w h - 1, y0) a)
    (flipK_spec (x0 + cs2b w h - 1, y0 + h - 1) b) hc
  have cr := hrec _ _ _ hrest (by dsimp only; omega)
  have dr := hdil _ _ _ hrest (by dsimp only; omega)
  have lr := cover_length cr
  dsimp only at lr
  have hRhalf : w * h ≤ 2 * ((w - cs2b w h) * h) := by
    rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right h (by omega)
  have hbox : ∀ x y, (⟨x0, y0, w, h⟩ : Box).mem x → (⟨x0, y0, w, h⟩ : Box).mem y →
      3 * d2sq x y ≤ 10 * (w * h) := fun x y hx hy =>
    (Nat.mul_le_mul_left 3 (d2sq_box_wh hx hy)).trans (euclid_sq_le_ten_thirds s3 s4)
  by_cases hl : cs2b w h ≤ 11 ∧ h ≤ 11
  · -- Leaf strip (`cs ≤ 11, h ≤ 11`): prefix/suffix from 211-instance kernel check; segment bound algebraic!
    have hc0 : Compat ⟨0, 0, w, h⟩ (toO ⟨x0, y0, w, h⟩ a) (toO ⟨x0, y0, w, h⟩ b) := by
      have h1 := ha.1; have h2 := hb.1; simp only [Box.mem] at h1 h2
      unfold Compat col at hc ⊢; simp only [toO] at hc ⊢
      refine ⟨fun ho => ?_, fun he => ?_⟩
      · have := hc.1 ho; omega
      · have := hc.2 he; omega
    have hsh0 : case2b go ⟨x0, y0, w, h⟩ a b =
        (case2b stPath ⟨0, 0, w, h⟩ (toO ⟨x0, y0, w, h⟩ a) (toO ⟨x0, y0, w, h⟩ b)).map (tr (x0, y0)) := by
      have ha1 := ha.1; have hb1 := hb.1; simp only [Box.mem] at ha1 hb1
      have hro := horig _ _ _ hrest (by dsimp only; omega)
      have fk1 : flipK (x0 + cs2b w h - 1, y0) a = flipK (cs2b w h - 1, 0) (toO ⟨x0, y0, w, h⟩ a) := by
        have := flipK_tr (x0, y0) (cs2b w h - 1, 0) (toO ⟨x0, y0, w, h⟩ a)
        simpa [tr, toO, show cs2b w h - 1 + x0 = x0 + cs2b w h - 1 by omega,
          show a.1 - x0 + x0 = a.1 by omega, show a.2 - y0 + y0 = a.2 by omega] using this
      have fk2 : flipK (x0 + cs2b w h - 1, y0 + h - 1) b =
          flipK (cs2b w h - 1, h - 1) (toO ⟨x0, y0, w, h⟩ b) := by
        have := flipK_tr (x0, y0) (cs2b w h - 1, h - 1) (toO ⟨x0, y0, w, h⟩ b)
        simpa [tr, toO, show cs2b w h - 1 + x0 = x0 + cs2b w h - 1 by omega,
          show h - 1 + y0 = y0 + h - 1 by omega,
          show b.1 - x0 + x0 = b.1 by omega, show b.2 - y0 + y0 = b.2 by omega] using this
      have fk2b := (flipK_spec (cs2b w h - 1, h - 1) (toO ⟨x0, y0, w, h⟩ b)).1
      unfold case2b ujR1 ujR2 ujS1 ujS2 Box.hix
      simp only [hl, and_self, ↓reduceIte, List.map_append, fk1, fk2, Nat.zero_add]
      have es0 : sPath ⟨x0, y0, w, h⟩ a b 0 =
          (sPath ⟨0, 0, w, h⟩ (toO ⟨x0, y0, w, h⟩ a) (toO ⟨x0, y0, w, h⟩ b) 0).map (tr (x0, y0)) := by
        have := sPath_shift x0 y0 ⟨0, 0, w, h⟩ (toO ⟨x0, y0, w, h⟩ a) (toO ⟨x0, y0, w, h⟩ b) 0
        have eB : boxShift x0 y0 ⟨0, 0, w, h⟩ = ⟨x0, y0, w, h⟩ := by simp [boxShift]
        rw [eB, tr_toO ha.1, tr_toO hb.1] at this; exact this
      have es1 : sPath ⟨x0, y0, w, h⟩ a b 1 =
          (sPath ⟨0, 0, w, h⟩ (toO ⟨x0, y0, w, h⟩ a) (toO ⟨x0, y0, w, h⟩ b) 1).map (tr (x0, y0)) := by
        have := sPath_shift x0 y0 ⟨0, 0, w, h⟩ (toO ⟨x0, y0, w, h⟩ a) (toO ⟨x0, y0, w, h⟩ b) 1
        have eB : boxShift x0 y0 ⟨0, 0, w, h⟩ = ⟨x0, y0, w, h⟩ := by simp [boxShift]
        rw [eB, tr_toO ha.1, tr_toO hb.1] at this; exact this
      rw [es0, es1]
      congr 1
      congr 1
      have hro0 : stPath ⟨cs2b w h, 0, w - cs2b w h, h⟩
          (cs2b w h, flipK (cs2b w h - 1, 0) (toO ⟨x0, y0, w, h⟩ a))
          (cs2b w h, h - 1 - flipK (cs2b w h - 1, h - 1) (toO ⟨x0, y0, w, h⟩ b)) =
          (stPath ⟨0, 0, w - cs2b w h, h⟩
            (0, flipK (cs2b w h - 1, 0) (toO ⟨x0, y0, w, h⟩ a))
            (0, h - 1 - flipK (cs2b w h - 1, h - 1) (toO ⟨x0, y0, w, h⟩ b))).map (tr (cs2b w h, 0)) := by
        have hhi0 : Inv1 ⟨cs2b w h, 0, w - cs2b w h, h⟩
            (cs2b w h, flipK (cs2b w h - 1, 0) (toO ⟨x0, y0, w, h⟩ a))
            (cs2b w h, h - 1 - flipK (cs2b w h - 1, h - 1) (toO ⟨x0, y0, w, h⟩ b)) := by
          have := c2b_rest (x0 := 0) (y0 := 0) ⟨s1, s2, s3, s4⟩ hhw h12 hcs
            (flipK_spec (0 + cs2b w h - 1, 0) (toO ⟨x0, y0, w, h⟩ a))
            (flipK_spec (0 + cs2b w h - 1, 0 + h - 1) (toO ⟨x0, y0, w, h⟩ b)) hc0
          simpa [Nat.zero_add] using this
        have e := solve_eq_stPath_origin hhi0 le_rfl
        simpa [stPath, toO] using e
      dsimp only at hro
      simp only [fk1, fk2] at hro
      rw [hro, hro0, List.map_map]
      simp only [toO, Nat.sub_self]
      have e1 : y0 + flipK (cs2b w h - 1, 0) (a.1 - x0, a.2 - y0) - y0 =
          flipK (cs2b w h - 1, 0) (a.1 - x0, a.2 - y0) := by omega
      have e2 : y0 + h - 1 - flipK (cs2b w h - 1, h - 1) (b.1 - x0, b.2 - y0) - y0 =
          h - 1 - flipK (cs2b w h - 1, h - 1) (b.1 - x0, b.2 - y0) := by omega
      rw [e1, e2]
      refine List.map_congr_left fun p _ => ?_
      unfold tr; simp only [Function.comp_apply, Prod.mk.injEq]; constructor <;> omega
    have ha' : toO ⟨x0, y0, w, h⟩ a = (0, 0) ∨ toO ⟨x0, y0, w, h⟩ a = (1, 0) ∨ toO ⟨x0, y0, w, h⟩ a = (0, 1) := by
      have h1 := ha.1; have h2 := ha.2; simp only [Box.mem, cond] at h1 h2
      unfold toO; simp only [Prod.mk.injEq]; omega
    have hb' : toO ⟨x0, y0, w, h⟩ b = (0, h - 1) ∨ toO ⟨x0, y0, w, h⟩ b = (1, h - 1) ∨
        toO ⟨x0, y0, w, h⟩ b = (0, h - 2) := by
      have h1 := hb.1; have h2 := hb.2; simp only [Box.mem, cond] at h1 h2
      unfold toO; simp only [Prod.mk.injEq]; omega
    obtain ⟨hpre0, hsuf0⟩ := c2bLeaf_preSuf s2 hl.2 h12 s3 hl.1 hn3 hn2a hc0 ha' hb'
    have hpre : ∀ S, S <+: case2b go ⟨x0, y0, w, h⟩ a b → SegLE 15 S := by
      rw [hsh0]; intro S hS
      obtain ⟨m, hm, rfl⟩ := prefix_map_inv hS
      exact (hpre0 m hm).map fun x _ y _ => d2sq_tr _ x y
    have hsuf : ∀ S, S <:+ case2b go ⟨x0, y0, w, h⟩ a b → SegLE 15 S := by
      rw [hsh0]; intro S hS
      obtain ⟨m, hm, rfl⟩ := suffix_map_inv hS
      exact (hsuf0 m hm).map fun x _ y _ => d2sq_tr _ x y
    refine ⟨hpre, hsuf, ?_⟩
    -- Segment bound `32` via `dil_seg3` on `sPath 0 ++ R ++ sPath 1`!
    have hstrip : Cover ⟨x0, y0, cs2b w h, h⟩
        [(a, ujS1 ⟨x0, y0, w, h⟩ a), (ujS2 ⟨x0, y0, w, h⟩ b, b)]
        [sPath ⟨x0, y0, w, h⟩ a b 0, sPath ⟨x0, y0, w, h⟩ a b 1] :=
      c2b_leaf (x0 := x0) (y0 := y0) ⟨s1, s2, s3, s4⟩ h12 hcs hl hc ha hb
    have hsp := (List.forall₂_cons.1 hstrip.1)
    have hP0 := hsp.1
    have hP1 := (List.forall₂_cons.1 hsp.2).1
    have hsm : ∀ p ∈ sPath ⟨x0, y0, w, h⟩ a b 0, (⟨x0, y0, cs2b w h, h⟩ : Box).mem p := fun p hp =>
      (hstrip.2.2 p).1 (by simp [hp])
    have hsm1 : ∀ p ∈ sPath ⟨x0, y0, w, h⟩ a b 1, (⟨x0, y0, cs2b w h, h⟩ : Box).mem p := fun p hp =>
      (hstrip.2.2 p).1 (by simp [hp])
    have hK11 : (cs2b w h - 1) ^ 2 + (h - 1) ^ 2 ≤ 15 ^ 2 := by
      calc (cs2b w h - 1) ^ 2 + (h - 1) ^ 2 ≤ 10 ^ 2 + 10 ^ 2 :=
            Nat.add_le_add (Nat.pow_le_pow_left (by omega) 2) (Nat.pow_le_pow_left (by omega) 2)
        _ ≤ 15 ^ 2 := by norm_num
    have hd0 : DilInv (sPath ⟨x0, y0, w, h⟩ a b 0) :=
      ⟨fun S hS => seg_box_euclid (hP0.2.2.infix hS.isInfix) (fun p hp => hsm p (hS.subset hp)) hK11,
       fun S hS => seg_box_euclid (hP0.2.2.infix hS.isInfix) (fun p hp => hsm p (hS.subset hp)) hK11,
       fun S hS x y hx hy => (seg_box_euclid (hP0.2.2.infix hS) (fun p hp => hsm p (hS.subset hp)) hK11 x y hx hy).trans
         (Nat.mul_le_mul_right _ (by norm_num))⟩
    have hd1 : DilInv (sPath ⟨x0, y0, w, h⟩ a b 1) :=
      ⟨fun S hS => seg_box_euclid (hP1.2.2.infix hS.isInfix) (fun p hp => hsm1 p (hS.subset hp)) hK11,
       fun S hS => seg_box_euclid (hP1.2.2.infix hS.isInfix) (fun p hp => hsm1 p (hS.subset hp)) hK11,
       fun S hS x y hx hy => (seg_box_euclid (hP1.2.2.infix hS) (fun p hp => hsm1 p (hS.subset hp)) hK11 x y hx hy).trans
         (Nat.mul_le_mul_right _ (by norm_num))⟩
    unfold case2b at hcov ⊢
    simp only [hl, and_self, ↓reduceIte] at hcov ⊢
    refine dil_seg3 hd0 dr hd1 hcov.path.2.2 hP0.2.1 cr.path.1
      (by unfold ujS1 Adj; dsimp only; omega) cr.path.2.1 hP1.1
      (by unfold ujS2 Adj; dsimp only; omega) ?_
    intro x hx y hy
    have hmem : ∀ p ∈ sPath ⟨x0, y0, w, h⟩ a b 0 ++ go ((⟨x0, y0, w, h⟩ : Box).hix (cs2b w h))
        (ujR1 ⟨x0, y0, w, h⟩ a) (ujR2 ⟨x0, y0, w, h⟩ b) ++ sPath ⟨x0, y0, w, h⟩ a b 1,
        (⟨x0, y0, w, h⟩ : Box).mem p := fun p hp => (hcov.2.2 p).1 (by simpa using hp)
    have := hbox x y (hmem x hx) (hmem y hy)
    unfold Box.hix ujR1 ujR2 ujS1 ujS2
    dsimp only
    rw [lr]; omega
  · -- Non-leaf `case2b`: `P1 ++ R ++ P2` with `w * h ≤ 6 * |P1|`, `w * h ≤ 6 * |P2|`, `w * h ≤ 2 * |R|`!
    have hlo := c2b_lo ⟨s1, s2, s3, s4⟩ hhw h12 hcs hl (flipK_spec (x0 + cs2b w h - 1, y0) a) ha
    have hhi := c2b_hi ⟨s1, s2, s3, s4⟩ hhw h12 hcs hl (flipK_spec (x0 + cs2b w h - 1, y0 + h - 1) b) hb
    have cl := hrec _ _ _ hlo (by dsimp only; omega)
    have ch := hrec _ _ _ hhi (by dsimp only; omega)
    have dl := hdil _ _ _ hlo (by dsimp only; omega)
    have dh := hdil _ _ _ hhi (by dsimp only; omega)
    have ll := cover_length cl
    have lh := cover_length ch
    dsimp only at ll lh
    have hdl := diam2_box cl hlo.1
    have hdh := diam2_box ch hhi.1
    unfold case2b ujR1 ujR2 ujS1 ujS2 at hcov ⊢
    dsimp only [Box.lox, Box.hix, Box.loy, Box.hiy] at hcov ⊢
    simp only [hl, ↓reduceIte] at hcov ⊢
    generalize cs2b w h = cs at *
    generalize flipK (x0 + cs - 1, y0) a = k1 at *
    generalize flipK (x0 + cs - 1, y0 + h - 1) b = k2 at *
    generalize go ⟨x0, y0, cs, h / 2⟩ a (x0 + cs - 1, y0 + k1) = P1 at *
    generalize go ⟨x0 + cs, y0, w - cs, h⟩ (x0 + cs, y0 + k1) (x0 + cs, y0 + h - 1 - k2) = R at *
    generalize go ⟨x0, y0 + h / 2, cs, h - h / 2⟩ (x0 + cs - 1, y0 + h - 1 - k2) b = P2 at *
    obtain ⟨c1, c2, c3, c4⟩ := hcs
    have hmem : ∀ p ∈ P1 ++ R ++ P2, (⟨x0, y0, w, h⟩ : Box).mem p :=
      fun p hp => (hcov.2.2 p).1 (by simpa using hp)
    have h6_1 : w * h ≤ 6 * (cs * (h / 2)) := by
      by_cases h9 : h ≤ 9
      · have : 8 ≤ h := by omega
        have : cs = 12 := by omega
        have : h / 2 = 4 := by omega
        nlinarith
      · have h10 : 10 ≤ h := by omega
        have e1 : 5 * h ≤ 11 * (h / 2) := by omega
        have e2 : 11 * w ≤ 30 * cs := by omega
        nlinarith
    have h6_2 : w * h ≤ 6 * (cs * (h - h / 2)) := by
      have : cs * (h / 2) ≤ cs * (h - h / 2) := Nat.mul_le_mul_left cs (by omega)
      omega
    have hP1ne : P1 ≠ [] := by rintro rfl; have := cl.path.1; simp at this
    have hP2ne : P2 ≠ [] := by rintro rfl; have := ch.path.1; simp at this
    have hRne : R ≠ [] := by rintro rfl; have := cr.path.1; simp at this
    have a1 : Adj (x0 + cs - 1, y0 + k1) (x0 + cs, y0 + k1) := by unfold Adj; dsimp only; omega
    have a2 : Adj (x0 + cs, y0 + h - 1 - k2) (x0 + cs - 1, y0 + h - 1 - k2) := by unfold Adj; dsimp only; omega
    have hseg := dil_seg3 dl dr dh hcov.path.2.2 cl.path.2.1 cr.path.1 a1 cr.path.2.1 ch.path.1 a2
      (fun x hx y hy => by have := hbox x y (hmem x hx) (hmem y hy); rw [lr]; omega)
    refine ⟨?_, ?_, hseg⟩
    · -- Prefix bound `15` for `P1 ++ R ++ P2`
      intro S hS x y hx hy
      rcases List.prefix_or_prefix_of_prefix hS (List.prefix_append (P1 ++ R) P2) with h12 | h3
      · -- inside `P1 ++ R`
        rcases List.prefix_or_prefix_of_prefix h12 (List.prefix_append P1 R) with h1 | h2
        · exact dl.1 S h1 x y hx hy
        · obtain ⟨S2, rfl⟩ := h2
          have hS2 : S2 <+: R := (List.prefix_append_right_inj P1).1 h12
          by_cases e2 : S2 = []
          · subst e2; rw [List.append_nil] at hx hy ⊢; exact dl.1 P1 (List.prefix_refl P1) x y hx hy
          · have hx1 : P1.head? = some x := by rw [← hx, List.head?_append_of_ne_nil _ hP1ne]
            have hy2 : S2.getLast? = some y := by rw [← hy, List.getLast?_append_of_ne_nil _ e2]
            have hv2 : S2.head? = some (x0 + cs, y0 + k1) := by rw [prefix_head? hS2 e2, cr.path.1]
            have hX := hdl x (List.mem_of_mem_head? hx1) (x0 + cs - 1, y0 + k1) (List.mem_of_getLast? cl.path.2.1)
            have hY := dr.1 S2 hS2 (x0 + cs, y0 + k1) y hv2 hy2
            have hbx : d2sq x y ≤ 20 * P1.length := by
              have := hbox x y (hmem x (hS.subset (List.mem_of_mem_head? hx)))
                (hmem y (hS.subset (List.mem_of_getLast? hy)))
              rw [ll]; omega
            have htriv := chain_d2sq (hcov.path.2.2.infix hS.isInfix) hx hy
            rw [List.length_append] at htriv ⊢
            exact num_box_corner hX hY a1 hbx htriv
      · -- contains all of `P1 ++ R`, hence all of `R` (`|B| ≤ 2 |R|`)
        have := hbox x y (hmem x (hS.subset (List.mem_of_mem_head? hx)))
          (hmem y (hS.subset (List.mem_of_getLast? hy)))
        have hlen : R.length ≤ S.length := by
          have := h3.length_le; simp only [List.length_append] at this; omega
        rw [lr] at hlen; omega
    · -- Suffix bound `15` for `P1 ++ R ++ P2`
      intro S hS x y hx hy
      rw [List.append_assoc] at hS
      rcases List.suffix_or_suffix_of_suffix hS (List.suffix_append P1 (R ++ P2)) with h23 | h1
      · -- inside `R ++ P2`
        rcases List.suffix_or_suffix_of_suffix h23 (List.suffix_append R P2) with h2 | h3
        · exact dh.2.1 S h2 x y hx hy
        · obtain ⟨S1, rfl⟩ := h3
          have hS1 : S1 <:+ R := by
            obtain ⟨t, ht⟩ := h23
            exact ⟨t, List.append_cancel_right (by rw [← ht, List.append_assoc])⟩
          by_cases e1 : S1 = []
          · subst e1; rw [List.nil_append] at hx hy ⊢; exact dh.2.1 P2 (List.suffix_refl P2) x y hx hy
          · have hx1 : S1.head? = some x := by rw [← hx, List.head?_append_of_ne_nil _ e1]
            have hy2 : P2.getLast? = some y := by rw [← hy, List.getLast?_append_of_ne_nil _ hP2ne]
            have hu1 : S1.getLast? = some (x0 + cs, y0 + h - 1 - k2) := by
              rw [suffix_getLast? hS1 e1, cr.path.2.1]
            have hX := hdh y (List.mem_of_getLast? hy2) (x0 + cs - 1, y0 + h - 1 - k2)
              (List.mem_of_mem_head? ch.path.1)
            have hY : d2sq (x0 + cs, y0 + h - 1 - k2) x ≤ 15 * S1.length := by
              rw [d2sq_comm]; exact dr.2.1 S1 hS1 x (x0 + cs, y0 + h - 1 - k2) hx1 hu1
            have hsub : ∀ p ∈ S1 ++ P2, p ∈ P1 ++ R ++ P2 := fun p hp => by
              have := hS.subset hp; rwa [List.append_assoc]
            have hbx : d2sq y x ≤ 20 * P2.length := by
              have := hbox y x (hmem y (hsub y (List.mem_of_getLast? hy)))
                (hmem x (hsub x (List.mem_of_mem_head? hx)))
              rw [lh]; omega
            have htriv : d2sq y x ≤ (P2.length + S1.length - 1) ^ 2 := by
              rw [d2sq_comm]
              have hS' : S1 ++ P2 <:+: P1 ++ R ++ P2 := by
                have := hS.isInfix; rwa [List.append_assoc]
              have := chain_d2sq (hcov.path.2.2.infix hS') hx hy
              rw [List.length_append, Nat.add_comm] at this; exact this
            rw [d2sq_comm, List.length_append, Nat.add_comm S1.length]
            exact num_box_corner hX hY a2.symm hbx htriv
      · -- contains all of `R ++ P2`, hence all of `R`
        have hsub : ∀ p ∈ S, p ∈ P1 ++ R ++ P2 := fun p hp => by
          have := hS.subset hp; rwa [List.append_assoc]
        have := hbox x y (hmem x (hsub x (List.mem_of_mem_head? hx)))
          (hmem y (hsub y (List.mem_of_getLast? hy)))
        have hlen : R.length ≤ S.length := by
          have := h1.length_le; simp only [List.length_append] at this; omega
        rw [lr] at hlen; omega

theorem stepB_dil {go : Box → Cell → Cell → List Cell} {B : Box} {a b : Cell} {ay by' : Bool}
    (hrec : RecOK go B) (hdil : RecDil go B) (hs : ShapeOK B) (hhw : B.h ≤ B.w)
    (h12 : 12 ≤ B.w) (hc : Compat B a b) (ha : NearC B (false, ay) a)
    (hb : NearC B (true, by') b) : DilInv (stepB go B a b) := by
  have s2 := hs.2.1; have had := ha.2; have hbd := hb.2; have ham := ha.1; have hbm := hb.1
  unfold Box.mem at ham hbm
  unfold stepB
  split_ifs with h3
  · cases ay <;> cases by' <;> simp only [Bool.cond_false, Bool.cond_true] at had hbd <;>
    first
    | exact case3_dil hrec hdil (by omega) (by omega) h3.2.2 (by omega) hc ha hb
    | omega
  · exact case1_dil hrec hdil hs hhw h12 hc ha hb

theorem stepF_dil {go : Box → Cell → Cell → List Cell} {B : Box} {a b : Cell}
    (hrec : RecOK go B) (hdil : RecDil go B) (horig : RecOrigin go B) (hinv : Inv1 B a b)
    (hhw : B.h ≤ B.w) (h12 : 12 ≤ B.w) (hf : First B a b) : DilInv (stepF go B a b) := by
  obtain ⟨hs, hc, ⟨kax, kay⟩, ⟨kbx, kby⟩, hne, ha, hb⟩ := hinv
  have had := ha.2; have hbd := hb.2; have ham := ha.1; have hbm := hb.1
  have s2 := hs.2.1
  unfold Box.mem at ham hbm
  unfold First at hf
  unfold stepF
  split_ifs with hb1 h3t hok htop
  · have hrecT : RecOK (fun B' a' b' => (go B'.T a'.swap b'.swap).map Prod.swap) B.T := by
      intro B' a' b' hi hlt
      have c := (hrec B'.T a'.swap b'.swap hi.transpose (by simp only [Box.T] at hlt ⊢; omega)).transpose
      simp only [List.map_cons, List.map_nil, Prod.swap_swap, Box.T_T] at c
      exact c
    have hdilT : RecDil (fun B' a' b' => (go B'.T a'.swap b'.swap).map Prod.swap) B.T := by
      intro B' a' b' hi hlt
      exact (hdil B'.T a'.swap b'.swap hi.transpose (by simp only [Box.T] at hlt ⊢; omega)).map
        fun x _ y _ => d2sq_swap x y
    have hinvT : Inv1 B.T a.swap b.swap := Inv1.transpose ⟨hs, hc, (kax, kay), (kbx, kby), hne, ha, hb⟩
    cases kax <;> cases kay <;> cases kbx <;> cases kby <;>
    simp only [Bool.cond_false, Bool.cond_true] at had hbd <;>
    first
    | exact absurd rfl hne
    | (have haT : NearC B.T (false, false) a.swap := by
         refine ⟨by unfold Box.mem Box.T; simp only [Prod.fst_swap, Prod.snd_swap]; omega, ?_⟩
         simp only [cond, Box.T, Prod.fst_swap, Prod.snd_swap]; omega
       have hbT : NearC B.T (true, false) b.swap := by
         refine ⟨by unfold Box.mem Box.T; simp only [Prod.fst_swap, Prod.snd_swap]; omega, ?_⟩
         simp only [cond, Box.T, Prod.fst_swap, Prod.snd_swap]; omega
       exact (case3_dil hrecT hdilT (by simp only [Box.T]; omega) (by simp only [Box.T]; omega)
         (by simp only [Box.T]; omega) (by simp only [Box.T]; omega) hinvT.2.1 haT hbT).map
         fun x _ y _ => d2sq_swap x y)
  · cases kax <;> cases kay <;> cases kbx <;> cases kby <;>
    simp only [Bool.cond_false, Bool.cond_true] at had hbd <;>
    first
    | exact absurd rfl hne
    | exact case2a_dil hrec hdil hs hhw h12 hok hc ha hb
    | omega
  · cases kax <;> cases kay <;> cases kbx <;> cases kby <;>
    simp only [Bool.cond_false, Bool.cond_true] at had hbd <;>
    first
    | exact absurd rfl hne
    | exact case2b_dil hrec hdil horig hs hhw h12 h3t hok hc ha hb
    | omega
  · have hinvY : Inv1 B (B.reflY a) (B.reflY b) :=
      Inv1.mirrorY ⟨hs, hc, (kax, kay), (kbx, kby), hne, ha, hb⟩
    cases kax <;> cases kbx <;> simp only [Bool.cond_false, Bool.cond_true] at had hbd <;>
    first
    | (have haY : NearC B (false, !kay) (B.reflY a) := by
         refine ⟨by unfold Box.mem Box.reflY; simp only; omega, ?_⟩
         cases kay <;> simp only [cond, Box.reflY, Bool.not_false, Bool.not_true] at had ⊢ <;> omega
       have hbY : NearC B (true, !kby) (B.reflY b) := by
         refine ⟨by unfold Box.mem Box.reflY; simp only; omega, ?_⟩
         cases kby <;> simp only [cond, Box.reflY, Bool.not_false, Bool.not_true] at hbd ⊢ <;> omega
       have hcov := stepB_cover hrec hs hhw h12 hinvY.2.1 haY hbY
       refine (stepB_dil hrec hdil hs hhw h12 hinvY.2.1 haY hbY).map (fun x hx y hy => ?_)
       exact d2sq_reflY ((hcov.2.2 x).1 (by simpa using hx)) ((hcov.2.2 y).1 (by simpa using hy)))
  · cases kax <;> cases kbx <;> simp only [Bool.cond_false, Bool.cond_true] at had hbd <;>
    first
    | exact stepB_dil hrec hdil hs hhw h12 hc ha hb
    | omega

theorem stepS_dil {go : Box → Cell → Cell → List Cell} {B : Box} {a b : Cell}
    (hrec : RecOK go B) (hdil : RecDil go B) (horig : RecOrigin go B) (hinv : Inv1 B a b)
    (hhw : B.h ≤ B.w) (h12 : 12 ≤ B.w) (hnr : ¬ (B.x0 + 1 < a.1 ∧ B.x0 + 1 < b.1)) :
    DilInv (stepS go B a b) := by
  unfold stepS
  split_ifs with hf
  · exact stepF_dil hrec hdil horig hinv hhw h12 hf
  · refine (stepF_dil hrec hdil horig hinv.symm hhw h12 ?_).reverse
    obtain ⟨hs, -, ⟨kax, kay⟩, ⟨kbx, kby⟩, hne, ⟨ham, had⟩, ⟨hbm, hbd⟩⟩ := hinv
    have s2 := hs.2.1
    unfold Box.mem at ham hbm
    unfold First at hf ⊢
    cases kax <;> cases kay <;> cases kbx <;> cases kby <;>
    simp only [Bool.cond_false, Bool.cond_true] at had hbd <;>
    first
    | exact absurd rfl hne
    | omega

theorem core_dil {go : Box → Cell → Cell → List Cell} {B : Box} {a b : Cell}
    (hrec : RecOK go B) (hdil : RecDil go B) (horig : RecOrigin go B) (hinv : Inv1 B a b)
    (hhw : B.h ≤ B.w) : DilInv (core go B a b) := by
  unfold core
  split_ifs with hw hr
  · exact DilInv.ofLeaf (leaf_cover hinv hhw hw) hw (hhw.trans hw)
  · obtain ⟨-, -, ⟨kax, kay⟩, -, -, ⟨ham, had⟩, ⟨hbm, -⟩⟩ := id hinv
    have hnr : ¬ (B.x0 + 1 < (B.refl a).1 ∧ B.x0 + 1 < (B.refl b).1) := by
      have ham' := ham; unfold Box.mem at ham'; unfold Box.refl; dsimp only
      cases kax <;> simp only [Bool.cond_false, Bool.cond_true] at had <;> omega
    have hcov := stepS_cover hrec hinv.mirror hhw (by omega) hnr
    refine (stepS_dil hrec hdil horig hinv.mirror hhw (by omega) hnr).map (fun x hx y hy => ?_)
    exact d2sq_refl ((hcov.2.2 x).1 (by simpa using hx)) ((hcov.2.2 y).1 (by simpa using hy))
  · exact stepS_dil hrec hdil horig hinv hhw (by omega) hr

theorem solve_dil : ∀ (n : ℕ) (B : Box) (a b : Cell), Inv1 B a b → B.w + B.h ≤ n →
    DilInv (solve n B a b)
  | 0, _, _, _, hinv, hn => by obtain ⟨⟨s1, -, -, -⟩, -⟩ := hinv; omega
  | n + 1, B, a, b, hinv, hn => by
    unfold solve
    split_ifs with hhw
    · exact core_dil (fun B' a' b' hi hlt => solve_cover n B' a' b' hi (by omega))
        (fun B' a' b' hi hlt => solve_dil n B' a' b' hi (by omega))
        (fun B' a' b' hi hlt => solve_eq_stPath_origin hi (by omega)) hinv hhw
    · refine (core_dil (go := solve n) (B := B.T)
        (fun B' a' b' hi hlt => solve_cover n B' a' b' hi (by simp only [Box.T] at hlt; omega))
        (fun B' a' b' hi hlt => solve_dil n B' a' b' hi (by simp only [Box.T] at hlt; omega))
        (fun B' a' b' hi hlt => solve_eq_stPath_origin hi (by simp only [Box.T] at hlt; omega))
        hinv.transpose (by simp only [Box.T]; omega)).map fun x _ y _ => d2sq_swap x y

/-- Dilation bound of the corner construction (Euclidean): for every segment `S`
of `stPath B a b` with ends `x`, `y`, `d2sq x y ≤ 32 · |S|`; for prefixes and
suffixes, `d2sq x y ≤ 15 · |S|`. -/
theorem stPath_dil {B : Box} {a b : Cell} (h : Inv1 B a b) : DilInv (stPath B a b) :=
  solve_dil _ B a b h le_rfl

/-- Dilation bound of the corner construction: for every segment `S` of
`stPath B a b` with ends `x` and `y`, the squared Euclidean distance of `x` and
`y` is at most `32` times the number of cells of `S`. -/
theorem stPath_dil_euclid {B : Box} {a b : Cell} (h : Inv1 B a b) {S : List Cell}
    (hS : S <:+: stPath B a b) {x y : Cell} (hx : S.head? = some x) (hy : S.getLast? = some y) :
    ((x.1 : ℤ) - y.1) ^ 2 + ((x.2 : ℤ) - y.2) ^ 2 ≤ 32 * S.length := by
  have h1 := (stPath_dil h).2.2 S hS x y hx hy
  rw [← d2sq_eq_euclid]
  exact_mod_cast h1

end StGilbert




