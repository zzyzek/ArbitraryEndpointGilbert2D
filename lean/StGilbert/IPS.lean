/-
SPDX-License-Identifier: CC0-1.0
Dedicated to the public domain under CC0 1.0 Universal.
-/
import StGilbert.Inv
import GridHam.Main

/-!
# One-path covers of boxes with both sides at least 4

The theorem of Itai, Papadimitriou and Szwarcfiter (1982), proved in Lean as
`GridHam.ips_characterization` (package `grid_ham`, repository
zzyzek/GridHam2D-Lean): a rectangular grid has a Hamiltonian path between
two distinct cells exactly when the cells are colour compatible and the
pair is not one of the forbidden cases, which occur only when a side is at
most 3. `ips_cover` restates the sufficient direction for a box with both
sides at least 4, in the terms of this library (`Cover`, `Compat`).

It is used for one-path jobs on small boxes, where the construction does not
need its own rules.
-/

namespace StGilbert

theorem chainAdjacent_isChain :
    ∀ {p : List Cell}, GridHam.chainAdjacent p = true → p.IsChain Adj
  | [], _ => .nil
  | [_], _ => .singleton _
  | a :: b :: l, h => by
    simp only [GridHam.chainAdjacent, Bool.and_eq_true, GridHam.adjacentB,
      decide_eq_true_eq] at h
    refine .cons_cons ?_ (chainAdjacent_isChain h.2)
    have h1 := h.1
    unfold GridHam.Adjacent at h1
    unfold Adj
    omega

/-- A Hamiltonian path of the `w × h` grid in the sense of `GridHam` is a
cover of the box at the origin. -/
theorem cover_of_validPath {w h : ℕ} {s t : Cell} {p : List Cell}
    (hp : GridHam.ValidPath w h s t p) : Cover ⟨0, 0, w, h⟩ [(s, t)] [p] := by
  obtain ⟨_, hhd, hlast, hnd, hin, hall, hch⟩ := hp
  refine ⟨List.Forall₂.cons ⟨hhd, hlast, chainAdjacent_isChain hch⟩ List.Forall₂.nil,
    by simpa using hnd, ?_⟩
  intro q
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, Box.mem]
  constructor
  · intro hq
    have h1 := hin q hq
    unfold GridHam.InBounds at h1
    omega
  · intro hq
    apply hall
    simp only [GridHam.allCoords, List.mem_flatMap, List.mem_range, List.mem_map]
    exact ⟨q.1, by omega, q.2, by omega, rfl⟩

theorem mul_mod_two_eq_one {a b : ℕ} : (a * b) % 2 = 1 ↔ (a % 2 = 1 ∧ b % 2 = 1) := by
  rw [Nat.mul_mod]
  rcases Nat.mod_two_eq_zero_or_one a with h1 | h1 <;>
    rcases Nat.mod_two_eq_zero_or_one b with h2 | h2 <;> simp [h1, h2]

/-- A box with both sides at least 4 has a one-path cover between any two
distinct colour-compatible cells (Itai, Papadimitriou, Szwarcfiter). -/
theorem ips_cover {B : Box} {s t : Cell} (hw : 4 ≤ B.w) (hh : 4 ≤ B.h)
    (hs : B.mem s) (ht : B.mem t) (hst : s ≠ t) (hc : Compat B s t) :
    ∃ P, Cover B [(s, t)] [P] := by
  obtain ⟨x0, y0, w, h⟩ := B
  obtain ⟨sx, sy⟩ := s
  obtain ⟨tx, ty⟩ := t
  simp only [Box.mem] at hs ht hw hh
  have hs' : GridHam.InBounds w h (sx - x0, sy - y0) := by
    unfold GridHam.InBounds; simp only; omega
  have ht' : GridHam.InBounds w h (tx - x0, ty - y0) := by
    unfold GridHam.InBounds; simp only; omega
  have hne : ((sx - x0, sy - y0) : Cell) ≠ (tx - x0, ty - y0) := by
    intro e
    simp only [Prod.mk.injEq] at e
    exact hst (Prod.ext (by simp only; omega) (by simp only; omega))
  have hacc : GridHam.IsAcceptable w h (sx - x0, sy - y0) (tx - x0, ty - y0) := by
    refine ⟨?_, ?_⟩
    · unfold GridHam.ColorCompatible GridHam.parity
      unfold Compat col at hc
      simp only at hc ⊢
      by_cases hodd : (w * h) % 2 = 1
      · simp only [hodd, ↓reduceIte]
        obtain ⟨h1, h2⟩ := hc.1 (mul_mod_two_eq_one.1 hodd)
        omega
      · simp only [hodd, ↓reduceIte]
        have h1 := hc.2 (fun e => hodd (mul_mod_two_eq_one.2 e))
        omega
    · unfold GridHam.IsForbidden
      have h1 : ¬ (w = 1 ∨ h = 1) := by omega
      have h2 : ¬ (w = 2 ∨ h = 2) := by omega
      have h3 : ¬ (w = 3 ∨ h = 3) := by omega
      simp [h1, h2, h3]
  obtain ⟨p, hp⟩ := (GridHam.ips_characterization w h _ _ hs' ht' hne).2 hacc
  have hc0 := (cover_of_validPath hp).translate (x0, y0)
  refine ⟨p.map (tr (x0, y0)), ?_⟩
  have e1 : tr (x0, y0) (sx - x0, sy - y0) = (sx, sy) := by
    simp only [tr, Prod.mk.injEq]; omega
  have e2 : tr (x0, y0) (tx - x0, ty - y0) = (tx, ty) := by
    simp only [tr, Prod.mk.injEq]; omega
  simpa only [List.map_cons, List.map_nil, e1, e2] using hc0

end StGilbert
