/-
SPDX-License-Identifier: CC0-1.0
Dedicated to the public domain under CC0 1.0 Universal.
-/
import StGilbert.NarrowMain

/-!
# The st-Gilbert path on every box

`stgFull B s t`: `stgAny` when both sides are at least 4, the IPS path
(`ipsBox`) otherwise. Everything is computable.

`stgFull_main`: for every box and any two distinct cells `s`, `t` of it,

1. a Hamiltonian path from `s` to `t` exists exactly when the problem is
   acceptable (`IpsAcc`: colour compatible and, when a side is at most 3,
   not one of the forbidden cases of Itai, Papadimitriou and Szwarcfiter);
2. when it is, `stgFull B s t` is one;
3. with both sides at least 4, every straight run has at most 42 cells
   (boxes with a side at most 3 can force runs as long as the box);
4. every segment `S` with ends `x`, `y` has
   `u · |x − y|² ≤ (94 u + 197 (w + h)) · |S|`, `u` the short side:
   dilation at most `94 + 197 · (1 + aspect)`.
-/

namespace StGilbert

open Long Narrow

/-- The `GridHam` chain condition from adjacency, for a list shifted to the
origin. -/
theorem chainAdjacent_of_isChain {x0 y0 : ℕ} :
    ∀ {P : List Cell}, P.IsChain Adj → (∀ c ∈ P, x0 ≤ c.1 ∧ y0 ≤ c.2) →
      GridHam.chainAdjacent (P.map (fun c => (c.1 - x0, c.2 - y0))) = true
  | [], _, _ => rfl
  | [_], _, _ => rfl
  | a :: b :: l, h, hm => by
    simp only [List.map_cons] at *
    simp only [GridHam.chainAdjacent, Bool.and_eq_true]
    refine ⟨?_, ?_⟩
    · have hab := (List.isChain_cons_cons.1 h).1
      have ha := hm a (by simp)
      have hb := hm b (by simp)
      simp only [GridHam.adjacentB, decide_eq_true_eq]
      unfold Adj at hab
      unfold GridHam.Adjacent
      simp only
      omega
    · have := chainAdjacent_of_isChain (List.isChain_cons_cons.1 h).2
        (fun c hc => hm c (List.mem_cons_of_mem _ hc))
      simpa using this

/-- A cover of a box, shifted to the origin, is a `GridHam` Hamiltonian path. -/
theorem validPath_of_cover {x0 y0 w h : ℕ} {s t : Cell} {P : List Cell}
    (hc : Cover ⟨x0, y0, w, h⟩ [(s, t)] [P]) :
    GridHam.ValidPath w h (s.1 - x0, s.2 - y0) (t.1 - x0, t.2 - y0)
      (P.map (fun c => (c.1 - x0, c.2 - y0))) := by
  obtain ⟨hne, hch, hmem⟩ := cover1_facts hc
  have hnd : P.Nodup := by simpa using hc.2.1
  have hiff : ∀ p, p ∈ P ↔ (⟨x0, y0, w, h⟩ : Box).mem p := by simpa using hc.2.2
  have hpath := hc.path
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [List.length_map, cover_length hc]
  · rw [List.head?_map, hpath.1]; rfl
  · rw [List.getLast?_map, hpath.2.1]; rfl
  · refine List.Nodup.map_on (fun a ha b hb e => ?_) hnd
    have h1 := hmem a ha
    have h2 := hmem b hb
    simp only [Box.mem] at h1 h2
    simp only [Prod.mk.injEq] at e
    exact Prod.ext (by omega) (by omega)
  · intro v hv
    obtain ⟨c, hc', rfl⟩ := List.mem_map.1 hv
    have := hmem c hc'
    simp only [Box.mem] at this
    unfold GridHam.InBounds
    simp only
    omega
  · intro v hv
    obtain ⟨hvx, hvy⟩ := (GridHam.mem_allCoords w h v).1 hv
    refine List.mem_map.2 ⟨(v.1 + x0, v.2 + y0), (hiff _).2 ?_, ?_⟩
    · simp only [Box.mem]; omega
    · simp only [Nat.add_sub_cancel]
  · exact chainAdjacent_of_isChain hch (fun c hc' => by
      have := hmem c hc'; simp only [Box.mem] at this; omega)

/-- With both sides at least 4, acceptability is colour compatibility. -/
theorem compat_of_ipsAcc {B : Box} {s t : Cell} (hs : B.mem s) (ht : B.mem t)
    (hacc : IpsAcc B s t) : Compat B s t := by
  obtain ⟨x0, y0, w, h⟩ := B
  obtain ⟨sx, sy⟩ := s
  obtain ⟨tx, ty⟩ := t
  simp only [Box.mem] at hs ht
  obtain ⟨hcc, -⟩ := hacc
  unfold GridHam.ColorCompatible GridHam.parity at hcc
  simp only at hcc
  unfold Compat col
  simp only
  refine ⟨fun hodd => ?_, fun heven => ?_⟩
  · have : (w * h) % 2 = 1 := mul_mod_two_eq_one.2 hodd
    simp only [this, ↓reduceIte] at hcc
    omega
  · have : ¬ (w * h) % 2 = 1 := fun e => heven (mul_mod_two_eq_one.1 e)
    simp only [this, ↓reduceIte] at hcc
    omega

/-- **The st-Gilbert path on every box.** -/
def stgFull (B : Box) (s t : Cell) : List Cell :=
  if 4 ≤ B.w ∧ 4 ≤ B.h then stgAny B s t else ipsBox B s t

/-- **The st-Gilbert path on every box**, any sizes, any two distinct cells:
a Hamiltonian path exists exactly when the problem is acceptable, and then
`stgFull` returns one; with both sides at least 4 every straight run has at
most 42 cells; every segment has `u · |x − y|² ≤ (94 u + 197 (w + h)) · |S|`
(`u` the short side, squared Euclidean distance). -/
theorem stgFull_main {B : Box} {s t : Cell} (hs : B.mem s) (ht : B.mem t) (hst : s ≠ t) :
    ((∃ P, Cover B [(s, t)] [P]) ↔ IpsAcc B s t) ∧
      (IpsAcc B s t → Cover B [(s, t)] [stgFull B s t]) ∧
      (4 ≤ B.w → 4 ≤ B.h → IpsAcc B s t → RunLE 41 (dirs (stgFull B s t))) ∧
      (IpsAcc B s t → ∀ S, S <:+: stgFull B s t → ∀ x y, S.head? = some x → S.getLast? = some y →
        ((min B.w B.h : ℕ) : ℤ) * (((x.1 : ℤ) - y.1) ^ 2 + ((x.2 : ℤ) - y.2) ^ 2) ≤
          (94 * ((min B.w B.h : ℕ) : ℤ) + 197 * ((B.w + B.h : ℕ) : ℤ)) * S.length) := by
  obtain ⟨x0, y0, w, h⟩ := B
  have hs' := hs
  have ht' := ht
  simp only [Box.mem] at hs' ht'
  have hsb : GridHam.InBounds w h (s.1 - x0, s.2 - y0) := by unfold GridHam.InBounds; simp only; omega
  have htb : GridHam.InBounds w h (t.1 - x0, t.2 - y0) := by unfold GridHam.InBounds; simp only; omega
  refine ⟨⟨fun ⟨P, hP⟩ => GridHam.hamPath_implies_acceptable w h _ _ hsb htb ⟨_, validPath_of_cover hP⟩,
    fun hacc => ⟨_, ipsBox_cover hs ht hst hacc⟩⟩, fun hacc => ?_, fun hw hh hacc => ?_, fun hacc => ?_⟩
  · unfold stgFull
    split_ifs with h4
    · exact (stgAny_main h4.1 h4.2 hs ht hst (compat_of_ipsAcc hs ht hacc)).1
    · exact ipsBox_cover hs ht hst hacc
  · unfold stgFull
    simp only [hw, hh, and_self, ↓reduceIte]
    exact (stgAny_main hw hh hs ht hst (compat_of_ipsAcc hs ht hacc)).2.1
  · unfold stgFull
    split_ifs with h4
    · exact (stgAny_main h4.1 h4.2 hs ht hst (compat_of_ipsAcc hs ht hacc)).2.2
    · -- a side at most 3: every path has `d1² ≤ (w + h) |S|`
      have c := ipsBox_cover hs ht hst hacc
      intro S hS x y hx hy
      have e := cover_dil_trivial c S hS x y hx hy
      have hu3 : min w h ≤ 3 := by simp only at h4; omega
      refine dil_of_d1 ?_
      calc min w h * d1 x y ^ 2 ≤ 3 * ((w + h) * S.length) := Nat.mul_le_mul hu3 e
        _ ≤ (94 * min w h + 197 * (w + h)) * S.length := dil_le_bound (by norm_num)

end StGilbert
