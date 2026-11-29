/-
SPDX-License-Identifier: CC0-1.0
Dedicated to the public domain under CC0 1.0 Universal.
-/
import StGilbert.FullMain

/-!
# Exact 2D Hilbert curve identity

On every power-of-two square `2^k × 2^k` (`k ≥ 2`) with bottom corner endpoints
`(0, 0)` and `(2^k - 1, 0)`, `stgFull` produces the exact standard 2D Hilbert
curve `hilbert2D k` (`stgFull_hilbert`).

The base cases `k = 2` (`4 × 4`) and `k = 3` (`8 × 8`) are checked directly
against the stored leaf table `LeafData.tab1` by `decide +kernel`; for `k ≥ 4`,
`stgFull` takes `stgRules → Inv1 → stPath → case3` (Rule 3 U-turn) and `case1`
(Rule 1 vertical cut), reproducing the four standard Hilbert quadrants.
-/

namespace StGilbert

/-- The standard 2D Hilbert space-filling curve on `2^k × 2^k` from `(0, 0)` to
`(2^k - 1, 0)` (`k ≥ 1`). -/
def hilbert2D : ℕ → List Cell
  | 0 => [(0, 0)]
  | 1 => [(0, 0), (0, 1), (1, 1), (1, 0)]
  | k + 2 =>
    let h := hilbert2D (k + 1)
    let m := 2 ^ (k + 1)
    h.map Prod.swap ++
      h.map (fun p => (p.1, p.2 + m)) ++
      h.map (fun p => (p.1 + m, p.2 + m)) ++
      h.reverse.map (fun p => (2 * m - 1 - p.2, p.1))

theorem hilbert2D_mem : ∀ k, ∀ p ∈ hilbert2D k, p.1 < 2 ^ k ∧ p.2 < 2 ^ k
  | 0, p, hp => by simp [hilbert2D] at hp; subst hp; simp
  | 1, p, hp => by
    simp only [hilbert2D, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> simp
  | k + 2, p, hp => by
    have ih := hilbert2D_mem (k + 1)
    have hm : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by ring
    rw [hm]
    simp only [hilbert2D, List.mem_append, List.mem_map, List.mem_reverse] at hp
    rcases hp with (((⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩) | ⟨q, hq, rfl⟩) | ⟨q, hq, rfl⟩)
    · have := ih q hq; simp only [Prod.fst_swap, Prod.snd_swap]; omega
    · have := ih q hq; dsimp only; omega
    · have := ih q hq; dsimp only; omega
    · have := ih q hq; dsimp only; omega

theorem leaf1_hilbert2_H : leafPath1 4 4 (0, 0) (3, 0) = hilbert2D 2 := by decide +kernel
theorem leaf1_hilbert2_V : leafPath1 4 4 (0, 0) (0, 3) = (hilbert2D 2).map Prod.swap := by decide +kernel
theorem leaf1_hilbert2_Q4 :
    leafPath1 4 4 (3, 3) (3, 0) = (hilbert2D 2).reverse.map (fun p => (3 - p.2, p.1)) := by decide +kernel
theorem leaf1_hilbert2_Q4T :
    leafPath1 4 4 (3, 3) (0, 3) = (hilbert2D 2).reverse.map (fun p => (p.1, 3 - p.2)) := by decide +kernel

theorem leaf1_hilbert3_H : leafPath1 8 8 (0, 0) (7, 0) = hilbert2D 3 := by decide +kernel
theorem leaf1_hilbert3_V : leafPath1 8 8 (0, 0) (0, 7) = (hilbert2D 3).map Prod.swap := by decide +kernel
theorem leaf1_hilbert3_Q4 :
    leafPath1 8 8 (7, 7) (7, 0) = (hilbert2D 3).reverse.map (fun p => (7 - p.2, p.1)) := by decide +kernel
theorem leaf1_hilbert3_Q4T :
    leafPath1 8 8 (7, 7) (0, 7) = (hilbert2D 3).reverse.map (fun p => (p.1, 7 - p.2)) := by decide +kernel

theorem flipK_odd_y (x y m : ℕ) (hm : 2 ≤ m) (hev : m % 2 = 0) :
    flipK (x, y + m - 1) (x, y) = 0 := by
  unfold flipK col; dsimp only; split_ifs <;> omega

theorem flipK_odd_x (x y m : ℕ) (hm : 2 ≤ m) (hev : m % 2 = 0) :
    flipK (x + m - 1, y) (x, y) = 0 := by
  unfold flipK col; dsimp only; split_ifs <;> omega

theorem two_pow_even {k : ℕ} (hk : 1 ≤ k) : 2 ^ k % 2 = 0 := by
  cases k with
  | zero => omega
  | succ j => rw [Nat.pow_succ]; omega

theorem two_pow_ge8 {k : ℕ} (hk : 3 ≤ k) : 8 ≤ 2 ^ k := by
  have : 2 ^ 3 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  omega

theorem two_mul_le_two_pow_succ : ∀ k, 2 ≤ k → 2 * k ≤ 2 ^ k + 2 ^ k
  | 0, h => by omega
  | 1, h => by omega
  | 2, _ => by norm_num
  | k + 3, _ => by
    have ih := two_mul_le_two_pow_succ (k + 2) (by omega)
    have hpow : 2 ^ (k + 3) = 2 * 2 ^ (k + 2) := by ring
    omega

theorem solve_case1_eq {n : ℕ} {B : Box} {a b : Cell}
    (hhw : B.h ≤ B.w) (hw12 : ¬ B.w ≤ 11) (hnl : ¬ (B.x0 + 1 < a.1 ∧ B.x0 + 1 < b.1))
    (hf : First B a b) (hb1 : ¬ b.1 ≤ B.x0 + 1)
    (htop : ¬ (B.y0 + B.h ≤ a.2 + 2 ∧ B.y0 + B.h ≤ b.2 + 2))
    (h3 : ¬ (a.2 ≤ B.y0 + 1 ∧ b.2 ≤ B.y0 + 1 ∧ 2 * B.w ≤ 3 * B.h)) :
    solve (n + 1) B a b = case1 (solve n) B a b := by
  simp only [solve, core, stepS, stepF, stepB, hhw, hw12, hnl, hf, hb1, htop, h3, ↓reduceIte]

theorem solve_case3_eq {n : ℕ} {B : Box} {a b : Cell}
    (hhw : B.h ≤ B.w) (hw12 : ¬ B.w ≤ 11) (hnl : ¬ (B.x0 + 1 < a.1 ∧ B.x0 + 1 < b.1))
    (hf : First B a b) (hb1 : ¬ b.1 ≤ B.x0 + 1)
    (htop : ¬ (B.y0 + B.h ≤ a.2 + 2 ∧ B.y0 + B.h ≤ b.2 + 2))
    (h3 : a.2 ≤ B.y0 + 1 ∧ b.2 ≤ B.y0 + 1 ∧ 2 * B.w ≤ 3 * B.h) :
    solve (n + 1) B a b = case3 (solve n) B a b := by
  simp only [solve, core, stepS, stepF, stepB, hhw, hw12, hnl, hf, hb1, htop, h3, and_self, ↓reduceIte]

theorem solve_case3T_eq {n : ℕ} {B : Box} {a b : Cell}
    (hhw : B.h ≤ B.w) (hw12 : ¬ B.w ≤ 11) (hnl : ¬ (B.x0 + 1 < a.1 ∧ B.x0 + 1 < b.1))
    (hf : First B a b) (hb1 : b.1 ≤ B.x0 + 1) (h3 : 2 * B.w ≤ 3 * B.h) :
    solve (n + 1) B a b =
      (case3 (fun B' a' b' => (solve n B'.T a'.swap b'.swap).map Prod.swap)
        B.T a.swap b.swap).map Prod.swap := by
  simp only [solve, core, stepS, stepF, hhw, hw12, hnl, hf, hb1, h3, ↓reduceIte]

theorem solve_reflX_rev_eq {n : ℕ} {B : Box} {a b : Cell}
    (hhw : B.h ≤ B.w) (hw12 : ¬ B.w ≤ 11)
    (hr : B.x0 + 1 < a.1 ∧ B.x0 + 1 < b.1)
    (hnl : ¬ (B.x0 + 1 < (B.refl b).1 ∧ B.x0 + 1 < (B.refl a).1))
    (hnf : ¬ First B (B.refl a) (B.refl b)) (hf : First B (B.refl b) (B.refl a)) :
    solve (n + 1) B a b = (solve (n + 1) B (B.refl b) (B.refl a)).reverse.map B.refl := by
  simp only [solve, core, stepS, hhw, hw12, hr, hnl, hnf, hf, and_self, ↓reduceIte]

theorem solve_reflY_rev_eq {n : ℕ} {B : Box} {a b : Cell}
    (hhw : B.h ≤ B.w) (hw12 : ¬ B.w ≤ 11)
    (hnl1 : ¬ (B.x0 + 1 < a.1 ∧ B.x0 + 1 < b.1))
    (hnl2 : ¬ (B.x0 + 1 < (B.reflY b).1 ∧ B.x0 + 1 < (B.reflY a).1))
    (hnf : ¬ First B a b) (hf : First B (B.reflY b) (B.reflY a))
    (ha1 : ¬ a.1 ≤ B.x0 + 1) (ha1' : ¬ (B.reflY a).1 ≤ B.x0 + 1)
    (htop : B.y0 + B.h ≤ b.2 + 2 ∧ B.y0 + B.h ≤ a.2 + 2)
    (hntop : ¬ (B.y0 + B.h ≤ (B.reflY b).2 + 2 ∧ B.y0 + B.h ≤ (B.reflY a).2 + 2)) :
    solve (n + 1) B a b = ((solve (n + 1) B (B.reflY b) (B.reflY a)).map B.reflY).reverse := by
  simp only [solve, core, stepS, stepF, hhw, hw12, hnl1, hnl2, hnf, hf, ha1, ha1', htop, hntop, and_self, ↓reduceIte]

theorem solve_hilbert_orient : ∀ k, 2 ≤ k → ∀ n x0 y0, 2 * k ≤ n →
    solve n ⟨x0, y0, 2 ^ k, 2 ^ k⟩ (x0, y0) (x0 + 2 ^ k - 1, y0) =
      (hilbert2D k).map (tr (x0, y0)) ∧
    solve n ⟨x0, y0, 2 ^ k, 2 ^ k⟩ (x0, y0) (x0, y0 + 2 ^ k - 1) =
      (hilbert2D k).map (fun p => (x0 + p.2, y0 + p.1)) ∧
    solve n ⟨x0, y0, 2 ^ k, 2 ^ k⟩ (x0 + 2 ^ k - 1, y0 + 2 ^ k - 1) (x0 + 2 ^ k - 1, y0) =
      (hilbert2D k).reverse.map (fun p => (x0 + 2 ^ k - 1 - p.2, y0 + p.1)) ∧
    solve n ⟨x0, y0, 2 ^ k, 2 ^ k⟩ (x0 + 2 ^ k - 1, y0 + 2 ^ k - 1) (x0, y0 + 2 ^ k - 1) =
      (hilbert2D k).reverse.map (fun p => (x0 + p.1, y0 + 2 ^ k - 1 - p.2)) := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => omega
    | succ k =>
      cases k with
      | zero =>
        -- k = 2 (4 × 4 leaf)
        intro n x0 y0 hn
        obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
        have h4 : 2 ^ (0 + 1 + 1) = 4 := by norm_num
        rw [h4]
        have eH : toO ⟨x0, y0, 4, 4⟩ (x0, y0) = (0, 0) := by simp [toO]
        have eR : toO ⟨x0, y0, 4, 4⟩ (x0 + 4 - 1, y0) = (3, 0) := by unfold toO; dsimp only; ext <;> omega
        have eT : toO ⟨x0, y0, 4, 4⟩ (x0, y0 + 4 - 1) = (0, 3) := by unfold toO; dsimp only; ext <;> omega
        have eC : toO ⟨x0, y0, 4, 4⟩ (x0 + 4 - 1, y0 + 4 - 1) = (3, 3) := by unfold toO; dsimp only; ext <;> omega
        refine ⟨?_, ?_, ?_, ?_⟩
        · unfold solve core leafPath
          dsimp only
          simp only [le_refl, ↓reduceIte, Nat.reduceLeDiff, eH, eR, leaf1_hilbert2_H]
        · unfold solve core leafPath
          dsimp only
          simp only [le_refl, ↓reduceIte, Nat.reduceLeDiff, eH, eT, leaf1_hilbert2_V, List.map_map]
          refine List.map_congr_left fun p _ => ?_
          simp [tr, Nat.add_comm]
        · unfold solve core leafPath
          dsimp only
          simp only [le_refl, ↓reduceIte, Nat.reduceLeDiff, eC, eR, leaf1_hilbert2_Q4, List.map_map]
          refine List.map_congr_left fun p hp => ?_
          have hmem := hilbert2D_mem 2 p (List.mem_reverse.1 hp)
          simp only [Function.comp_apply, tr, Prod.mk.injEq]
          exact ⟨by omega, by omega⟩
        · unfold solve core leafPath
          dsimp only
          simp only [le_refl, ↓reduceIte, Nat.reduceLeDiff, eC, eT, leaf1_hilbert2_Q4T, List.map_map]
          refine List.map_congr_left fun p hp => ?_
          have hmem := hilbert2D_mem 2 p (List.mem_reverse.1 hp)
          simp only [Function.comp_apply, tr, Prod.mk.injEq]
          exact ⟨by omega, by omega⟩
      | succ k =>
        cases k with
        | zero =>
          -- k = 3 (8 × 8 leaf)
          intro n x0 y0 hn
          obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
          have h8 : 2 ^ (0 + 1 + 1 + 1) = 8 := by norm_num
          rw [h8]
          have eH : toO ⟨x0, y0, 8, 8⟩ (x0, y0) = (0, 0) := by simp [toO]
          have eR : toO ⟨x0, y0, 8, 8⟩ (x0 + 8 - 1, y0) = (7, 0) := by unfold toO; dsimp only; ext <;> omega
          have eT : toO ⟨x0, y0, 8, 8⟩ (x0, y0 + 8 - 1) = (0, 7) := by unfold toO; dsimp only; ext <;> omega
          have eC : toO ⟨x0, y0, 8, 8⟩ (x0 + 8 - 1, y0 + 8 - 1) = (7, 7) := by unfold toO; dsimp only; ext <;> omega
          refine ⟨?_, ?_, ?_, ?_⟩
          · unfold solve core leafPath
            dsimp only
            simp only [le_refl, ↓reduceIte, Nat.reduceLeDiff, eH, eR, leaf1_hilbert3_H]
          · unfold solve core leafPath
            dsimp only
            simp only [le_refl, ↓reduceIte, Nat.reduceLeDiff, eH, eT, leaf1_hilbert3_V, List.map_map]
            refine List.map_congr_left fun p _ => ?_
            simp [tr, Nat.add_comm]
          · unfold solve core leafPath
            dsimp only
            simp only [le_refl, ↓reduceIte, Nat.reduceLeDiff, eC, eR, leaf1_hilbert3_Q4, List.map_map]
            refine List.map_congr_left fun p hp => ?_
            have hmem := hilbert2D_mem 3 p (List.mem_reverse.1 hp)
            simp only [Function.comp_apply, tr, Prod.mk.injEq]
            exact ⟨by omega, by omega⟩
          · unfold solve core leafPath
            dsimp only
            simp only [le_refl, ↓reduceIte, Nat.reduceLeDiff, eC, eT, leaf1_hilbert3_Q4T, List.map_map]
            refine List.map_congr_left fun p hp => ?_
            have hmem := hilbert2D_mem 3 p (List.mem_reverse.1 hp)
            simp only [Function.comp_apply, tr, Prod.mk.injEq]
            exact ⟨by omega, by omega⟩
        | succ j =>
          -- Inductive step: side = 2 ^ (j + 4) = 2 * m with m = 2 ^ (j + 3) ≥ 8
          intro n x0 y0 hn
          have ih3 := ih (by omega)
          set m := 2 ^ (j + 3) with hm_def
          have hm8 : 8 ≤ m := two_pow_ge8 (by omega)
          have hmev : m % 2 = 0 := two_pow_even (by omega)
          have h2m : 2 ^ (j + 4) = 2 * m := by show 2 ^ ((j + 3) + 1) = 2 * 2 ^ (j + 3); ring
          obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
          obtain ⟨n'', rfl⟩ : ∃ n'', n' = n'' + 1 := ⟨n' - 1, by omega⟩
          have hn'' : 2 * (j + 3) ≤ n'' := by omega
          have hn' : 2 * (j + 3) ≤ n'' + 1 := by omega
          -- Helper: the 2m × m top rectangle splits by `case1` into two `H` squares
          have hTop : ∀ a0 b0,
              solve (n'' + 1) ⟨a0, b0, 2 * m, m⟩ (a0, b0) (a0 + 2 * m - 1, b0) =
                (hilbert2D (j + 3)).map (tr (a0, b0)) ++
                  (hilbert2D (j + 3)).map (tr (a0 + m, b0)) := by
            intro a0 b0
            have hcut : cut1 (2 * m) m = m := by unfold cut1; split_ifs <;> omega
            have hfk : flipK (a0 + m - 1, b0) (a0, b0) = 0 := flipK_odd_x a0 b0 m (by omega) hmev
            have hsub1 : (⟨a0, b0, 2 * m, m⟩ : Box).lox m = ⟨a0, b0, m, m⟩ := rfl
            have hsub2 : (⟨a0, b0, 2 * m, m⟩ : Box).hix m = ⟨a0 + m, b0, m, m⟩ := by
              simp [Box.hix]; omega
            have hfirst : First ⟨a0, b0, 2 * m, m⟩ (a0, b0) (a0 + 2 * m - 1, b0) := by
              unfold First; dsimp only; omega
            have hstep : solve (n'' + 1) ⟨a0, b0, 2 * m, m⟩ (a0, b0) (a0 + 2 * m - 1, b0) =
                case1 (solve n'') ⟨a0, b0, 2 * m, m⟩ (a0, b0) (a0 + 2 * m - 1, b0) :=
              solve_case1_eq (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
                hfirst (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
            rw [hstep]
            unfold case1 j1v j1u
            simp only [hcut, hfk, Nat.add_zero, hsub1, hsub2]
            have e1 := (ih3 n'' a0 b0 hn'').1
            have e2 := (ih3 n'' (a0 + m) b0 hn'').1
            rw [show a0 + 2 * m - 1 = (a0 + m) + m - 1 by omega]
            rw [e1, e2]
          have hr3 : r3h (2 * m) = m := by unfold r3h; split_ifs <;> omega
          have hdiv : 2 * m / 2 = m := by omega
          have hHilb : hilbert2D (j + 4) =
              (hilbert2D (j + 3)).map Prod.swap ++
                (hilbert2D (j + 3)).map (fun p => (p.1, p.2 + m)) ++
                (hilbert2D (j + 3)).map (fun p => (p.1 + m, p.2 + m)) ++
                (hilbert2D (j + 3)).reverse.map (fun p => (2 * m - 1 - p.2, p.1)) := rfl
          -- 1. H(j + 4)
          have resH : solve (n'' + 1 + 1) ⟨x0, y0, 2 * m, 2 * m⟩ (x0, y0) (x0 + 2 * m - 1, y0) =
              (hilbert2D (j + 4)).map (tr (x0, y0)) := by
            have hfirst : First ⟨x0, y0, 2 * m, 2 * m⟩ (x0, y0) (x0 + 2 * m - 1, y0) := by
              unfold First; dsimp only; omega
            have hstep : solve (n'' + 1 + 1) ⟨x0, y0, 2 * m, 2 * m⟩ (x0, y0) (x0 + 2 * m - 1, y0) =
                case3 (solve (n'' + 1)) ⟨x0, y0, 2 * m, 2 * m⟩ (x0, y0) (x0 + 2 * m - 1, y0) :=
              solve_case3_eq (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
                hfirst (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
            rw [hstep]
            unfold case3 h3j1v h3j2v h3j1u h3j2u
            have hfk1 : flipK (x0, y0 + m - 1) (x0, y0) = 0 := flipK_odd_y x0 y0 m (by omega) hmev
            have hfk2 : flipK (x0 + 2 * m - 1, y0 + m - 1) (x0 + 2 * m - 1, y0) = 0 :=
              flipK_odd_y (x0 + 2 * m - 1) y0 m (by omega) hmev
            simp only [hr3, hdiv, hfk1, hfk2, Nat.add_zero, Nat.sub_zero,
              Box.loy, Box.hiy, Box.lox, Box.hix, show 2 * m - m = m by omega]
            rw [(ih3 (n'' + 1) x0 y0 hn').2.1, hTop x0 (y0 + m)]
            have eQ4 := (ih3 (n'' + 1) (x0 + m) y0 hn').2.2.1
            rw [show x0 + 2 * m - 1 = (x0 + m) + m - 1 by omega]
            rw [eQ4, hHilb]
            simp only [List.map_append, List.map_map, List.append_assoc]
            refine congrArg₂ List.append ?_ (congrArg₂ List.append ?_ (congrArg₂ List.append ?_ ?_))
            · refine List.map_congr_left fun p _ => by simp [tr, Nat.add_comm]
            · refine List.map_congr_left fun p _ => by simp [tr]; omega
            · refine List.map_congr_left fun p _ => by simp [tr]; omega
            · refine List.map_congr_left fun p hp => ?_
              have hmem := hilbert2D_mem (j + 3) p (List.mem_reverse.1 hp)
              simp only [Function.comp_apply, tr, Prod.mk.injEq]
              exact ⟨by omega, by omega⟩
          -- 2. V(j + 4)
          have resV : solve (n'' + 1 + 1) ⟨x0, y0, 2 * m, 2 * m⟩ (x0, y0) (x0, y0 + 2 * m - 1) =
              (hilbert2D (j + 4)).map (fun p => (x0 + p.2, y0 + p.1)) := by
            have hfirst : First ⟨x0, y0, 2 * m, 2 * m⟩ (x0, y0) (x0, y0 + 2 * m - 1) := by
              unfold First; dsimp only; omega
            have hstep : solve (n'' + 1 + 1) ⟨x0, y0, 2 * m, 2 * m⟩ (x0, y0) (x0, y0 + 2 * m - 1) =
                (case3 (fun B' a' b' => (solve (n'' + 1) B'.T a'.swap b'.swap).map Prod.swap)
                  (⟨x0, y0, 2 * m, 2 * m⟩ : Box).T (y0, x0) (y0 + 2 * m - 1, x0)).map Prod.swap :=
              solve_case3T_eq (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
                hfirst (by dsimp only; omega) (by dsimp only; omega)
            rw [hstep]
            unfold case3 h3j1v h3j2v h3j1u h3j2u
            have hfk1 : flipK (y0, x0 + m - 1) (y0, x0) = 0 := flipK_odd_y y0 x0 m (by omega) hmev
            have hfk2 : flipK (y0 + 2 * m - 1, x0 + m - 1) (y0 + 2 * m - 1, x0) = 0 :=
              flipK_odd_y (y0 + 2 * m - 1) x0 m (by omega) hmev
            have hsw : ∀ L : List Cell, (L.map Prod.swap).map Prod.swap = L := fun L => by
              rw [List.map_map]; simp [Function.comp_def]
            simp only [Box.T, hr3, hdiv, hfk1, hfk2, Nat.add_zero, Nat.sub_zero,
              Box.loy, Box.hiy, Box.lox, Box.hix, show 2 * m - m = m by omega,
              Prod.swap_prod_mk, List.map_append, hsw]
            have hSub2 : solve (n'' + 1) ⟨x0 + m, y0, m, 2 * m⟩ (x0 + m, y0) (x0 + m, y0 + 2 * m - 1) =
                ((hilbert2D (j + 3)).map (tr (y0, x0 + m)) ++
                  (hilbert2D (j + 3)).map (tr (y0 + m, x0 + m))).map Prod.swap := by
              have hTstep : solve (n'' + 1) ⟨x0 + m, y0, m, 2 * m⟩ (x0 + m, y0) (x0 + m, y0 + 2 * m - 1) =
                  (solve (n'' + 1) ⟨y0, x0 + m, 2 * m, m⟩ (y0, x0 + m) (y0 + 2 * m - 1, x0 + m)).map Prod.swap := by
                conv_lhs => unfold solve
                conv_rhs => unfold solve
                dsimp only
                simp only [show ¬ (2 * m ≤ m) by omega, show m ≤ 2 * m by omega, ↓reduceIte,
                  Box.T, Prod.swap_prod_mk]
              rw [hTstep, hTop y0 (x0 + m)]
            rw [(ih3 (n'' + 1) x0 y0 hn').1, hSub2]
            have eQ4T := (ih3 (n'' + 1) x0 (y0 + m) hn').2.2.2
            rw [show y0 + 2 * m - 1 = (y0 + m) + m - 1 by omega]
            rw [eQ4T, hHilb]
            simp only [List.map_append, List.map_map, List.append_assoc]
            refine congrArg₂ List.append ?_ (congrArg₂ List.append ?_ (congrArg₂ List.append ?_ ?_))
            · refine List.map_congr_left fun p _ => by simp [tr, Nat.add_comm]
            · refine List.map_congr_left fun p _ => by simp [tr]; omega
            · refine List.map_congr_left fun p _ => by simp [tr]; omega
            · refine List.map_congr_left fun p hp => ?_
              have hmem := hilbert2D_mem (j + 3) p (List.mem_reverse.1 hp)
              simp only [Function.comp_apply]
              exact Prod.ext rfl (by dsimp only; omega)
          -- 3. Q4(j + 4): reflects X and reverses V(j + 4)
          have resQ4 : solve (n'' + 1 + 1) ⟨x0, y0, 2 * m, 2 * m⟩ (x0 + 2 * m - 1, y0 + 2 * m - 1)
              (x0 + 2 * m - 1, y0) =
              (hilbert2D (j + 4)).reverse.map (fun p => (x0 + 2 * m - 1 - p.2, y0 + p.1)) := by
            let B : Box := ⟨x0, y0, 2 * m, 2 * m⟩
            have hrb1 : B.refl (x0 + 2 * m - 1, y0 + 2 * m - 1) = (x0, y0 + 2 * m - 1) := by
              unfold Box.refl B; dsimp only; ext <;> omega
            have hrb2 : B.refl (x0 + 2 * m - 1, y0) = (x0, y0) := by
              unfold Box.refl B; dsimp only; ext <;> omega
            have hstep : solve (n'' + 1 + 1) B (x0 + 2 * m - 1, y0 + 2 * m - 1) (x0 + 2 * m - 1, y0) =
                (solve (n'' + 1 + 1) B (x0, y0) (x0, y0 + 2 * m - 1)).reverse.map B.refl := by
              have h := solve_reflX_rev_eq (n := n'' + 1) (B := B)
                (a := (x0 + 2 * m - 1, y0 + 2 * m - 1)) (b := (x0 + 2 * m - 1, y0))
                (by dsimp only [B]; omega) (by dsimp only [B]; omega) (by dsimp only [B]; omega)
                (by rw [hrb1, hrb2]; dsimp only [B]; omega)
                (by rw [hrb1, hrb2]; unfold First; dsimp only [B]; omega)
                (by rw [hrb1, hrb2]; unfold First; dsimp only [B]; omega)
              rw [hrb1, hrb2] at h; exact h
            rw [hstep, resV, ← List.map_reverse, List.map_map]
            refine List.map_congr_left fun p hp => ?_
            have hmem := hilbert2D_mem (j + 4) p (List.mem_reverse.1 hp)
            rw [h2m] at hmem
            simp only [Function.comp_apply, B, Box.refl]
            exact Prod.ext (by dsimp only; omega) rfl
          -- 4. Q4T(j + 4): reflects Y and reverses H(j + 4)
          have resQ4T : solve (n'' + 1 + 1) ⟨x0, y0, 2 * m, 2 * m⟩ (x0 + 2 * m - 1, y0 + 2 * m - 1)
              (x0, y0 + 2 * m - 1) =
              (hilbert2D (j + 4)).reverse.map (fun p => (x0 + p.1, y0 + 2 * m - 1 - p.2)) := by
            let B : Box := ⟨x0, y0, 2 * m, 2 * m⟩
            have hry1 : B.reflY (x0 + 2 * m - 1, y0 + 2 * m - 1) = (x0 + 2 * m - 1, y0) := by
              unfold Box.reflY B; dsimp only; ext <;> omega
            have hry2 : B.reflY (x0, y0 + 2 * m - 1) = (x0, y0) := by
              unfold Box.reflY B; dsimp only; ext <;> omega
            have hstep : solve (n'' + 1 + 1) B (x0 + 2 * m - 1, y0 + 2 * m - 1) (x0, y0 + 2 * m - 1) =
                ((solve (n'' + 1 + 1) B (x0, y0) (x0 + 2 * m - 1, y0)).map B.reflY).reverse := by
              have h := solve_reflY_rev_eq (n := n'' + 1) (B := B)
                (a := (x0 + 2 * m - 1, y0 + 2 * m - 1)) (b := (x0, y0 + 2 * m - 1))
                (by dsimp only [B]; omega) (by dsimp only [B]; omega) (by dsimp only [B]; omega)
                (by rw [hry1, hry2]; dsimp only [B]; omega)
                (by unfold First; dsimp only [B]; omega)
                (by rw [hry1, hry2]; unfold First; dsimp only [B]; omega)
                (by dsimp only [B]; omega) (by rw [hry1]; dsimp only [B]; omega)
                (by dsimp only [B]; omega) (by rw [hry1, hry2]; dsimp only [B]; omega)
              rw [hry1, hry2] at h; exact h
            rw [hstep, resH, List.map_map, ← List.map_reverse]
            refine List.map_congr_left fun p hp => ?_
            have hmem := hilbert2D_mem (j + 4) p (List.mem_reverse.1 hp)
            rw [h2m] at hmem
            simp only [Function.comp_apply, B, Box.reflY, tr, Prod.mk.injEq]
            exact ⟨by omega, by omega⟩
          rw [h2m]
          exact ⟨resH, resV, resQ4, resQ4T⟩

/-- **Exact 2D Hilbert curve identity**: on every power-of-two square
`2^k × 2^k` (`k ≥ 2`) with bottom corner endpoints `(0, 0)` and `(2^k - 1, 0)`,
`stgFull` equals `hilbert2D k`. -/
theorem stgFull_hilbert {k : ℕ} (hk : 2 ≤ k) :
    stgFull ⟨0, 0, 2 ^ k, 2 ^ k⟩ (0, 0) (2 ^ k - 1, 0) = hilbert2D k := by
  have h4 : 4 ≤ 2 ^ k := by
    have : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    omega
  have hev : 2 ^ k % 2 = 0 := two_pow_even (by omega)
  have hinv : Inv1 ⟨0, 0, 2 ^ k, 2 ^ k⟩ (0, 0) (2 ^ k - 1, 0) := by
    refine ⟨⟨h4, h4, by dsimp only; omega, by dsimp only; omega⟩,
      ⟨fun h => by dsimp only at h; omega, fun _ => by simp only [col]; omega⟩,
      (false, false), (true, false), by decide,
      ⟨⟨Nat.zero_le _, by dsimp only; omega, Nat.zero_le _, by dsimp only; omega⟩,
        by simp only [Bool.cond_false]; omega⟩,
      ⟨⟨Nat.zero_le _, by dsimp only; omega, Nat.zero_le _, by dsimp only; omega⟩,
        by simp only [Bool.cond_true, Bool.cond_false]; omega⟩⟩
  unfold stgFull stgAny stgPath stgRules stPath
  simp only [h4, and_self, ↓reduceIte, show 4 * 2 ^ k ≤ 9 * 2 ^ k by omega, hinv]
  have h := (solve_hilbert_orient k hk (2 ^ k + 2 ^ k) 0 0 (two_mul_le_two_pow_succ k hk)).1
  have htr : tr (0, 0) = id := funext fun p => by simp [tr]
  simpa [htr] using h

end StGilbert
