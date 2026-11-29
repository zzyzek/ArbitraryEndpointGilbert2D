/-
SPDX-License-Identifier: CC0-1.0
Dedicated to the public domain under CC0 1.0 Universal.
-/
import StGilbert.TwoComplete
import StGilbert.IPS

/-!
# Colour counts of paths and covers

`dcol L`: cells of colour 0 minus cells of colour 1. Along a path the
colours alternate, so `dcol` of a path depends only on its ends (`bal`).
A box with even area and sides at least 4 has `dcol = 0`: it has a
Hamiltonian path between two adjacent cells (`ips_cover`), and every cover
lists the same cells. Consequence (`wCover_adm`): the ports of a two-path
cover of such a box are admissible: different colours if the ends have
different colours, both the other colour if the ends have the same colour.
-/

namespace StGilbert.Two

/-- Colour 0 cells minus colour 1 cells. -/
def dcol (L : List Cell) : ℤ :=
  (L.countP fun p => decide (col p = 0) : ℤ) - (L.countP fun p => decide (col p = 1) : ℤ)

/-- `dcol` of a path from `a` to `b`. -/
def bal (a b : Cell) : ℤ := if col a = col b then (if col a = 0 then 1 else -1) else 0

theorem dcol_cons (p : Cell) (L : List Cell) :
    dcol (p :: L) = (if col p = 0 then 1 else -1) + dcol L := by
  unfold dcol
  have h := col_lt p
  rcases (show col p = 0 ∨ col p = 1 by omega) with h0 | h1
  · simp [h0]; ring
  · simp [h1]; ring

theorem col_adj {p q : Cell} (h : Adj p q) : col q = 1 - col p := by
  unfold Adj at h; unfold col; omega

theorem dcol_path : ∀ {P : List Cell} {a b : Cell}, IsPathFT P a b → dcol P = bal a b
  | [], _, _, h => by simp [IsPathFT] at h
  | [x], a, b, h => by
    obtain ⟨hh, hl, -⟩ := h
    simp only [List.head?_cons, Option.some.injEq, List.getLast?_singleton] at hh hl
    subst hh hl
    rw [dcol_cons]
    unfold bal dcol
    simp
  | x :: y :: rest, a, b, h => by
    obtain ⟨hh, hl, hc⟩ := h
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    obtain ⟨hxy, hc'⟩ := List.isChain_cons_cons.1 hc
    have ih := dcol_path (P := y :: rest) (a := y) (b := b)
      ⟨rfl, by simpa using hl, hc'⟩
    rw [dcol_cons, ih]
    have hy := col_adj hxy
    have hx := col_lt x
    have hb := col_lt b
    unfold bal
    rcases (show col x = 0 ∨ col x = 1 by omega) with h0 | h0 <;>
      rcases (show col b = 0 ∨ col b = 1 by omega) with h1 | h1 <;>
      simp [h0, h1, hy]

theorem dcol_perm {L M : List Cell} (h : L.Perm M) : dcol L = dcol M := by
  unfold dcol; rw [h.countP_eq, h.countP_eq]

/-- Two duplicate-free lists with the same members have the same `dcol`. -/
theorem dcol_of_mem {L M : List Cell} (hL : L.Nodup) (hM : M.Nodup) (h : ∀ p, p ∈ L ↔ p ∈ M) :
    dcol L = dcol M :=
  dcol_perm ((List.perm_ext_iff_of_nodup hL hM).2 h)

/-- An even box with sides at least 4: every cover lists cells with `dcol = 0`. -/
theorem dcol_cover_even {U V : ℕ} {J : List (Cell × Cell)} {S : List (List Cell)}
    (hU : 4 ≤ U) (hV : 4 ≤ V) (he : U * V % 2 = 0) (hc : Cover (boxO U V) J S) :
    dcol S.flatten = 0 := by
  have hcomp : Compat (boxO U V) (0, 0) (1, 0) := by
    unfold Compat col boxO
    simp only
    have := even_iff.1 he
    exact ⟨fun h => absurd h this, fun _ => by omega⟩
  obtain ⟨P, hP⟩ := ips_cover (B := boxO U V) (s := (0, 0)) (t := (1, 0)) hU hV
    (by simp only [boxO, Box.mem]; omega) (by simp only [boxO, Box.mem]; omega) (by simp) hcomp
  have h1 : dcol P = 0 := by
    rw [dcol_path hP.path]; unfold bal col; simp
  obtain ⟨-, hnd, hmem⟩ := hc
  obtain ⟨-, hnd', hmem'⟩ := hP
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at hnd' hmem'
  rw [dcol_of_mem hnd hnd' (fun p => by rw [hmem p, hmem' p]), h1]

theorem dcol_append (L M : List Cell) : dcol (L ++ M) = dcol L + dcol M := by
  unfold dcol; simp only [List.countP_append]; push_cast; ring

/-- The ports of a two-path cover of an even box are admissible. -/
theorem cover2_adm {U V : ℕ} {s t x y : Cell} {P1 P2 : List Cell}
    (hU : 4 ≤ U) (hV : 4 ≤ V) (he : U * V % 2 = 0)
    (hc : Cover (boxO U V) [(s, x), (y, t)] [P1, P2]) :
    (col s = col t → col x = 1 - col s ∧ col y = 1 - col s) ∧ (col s ≠ col t → col x ≠ col y) := by
  have h0 := dcol_cover_even hU hV he hc
  have hp1 : IsPathFT P1 s x := (List.forall₂_cons.1 hc.1).1
  have hp2 : IsPathFT P2 y t := (List.forall₂_cons.1 (List.forall₂_cons.1 hc.1).2).1
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, dcol_append,
    dcol_path hp1, dcol_path hp2] at h0
  unfold bal at h0
  have := col_lt s; have := col_lt t; have := col_lt x; have := col_lt y
  constructor
  · intro hst
    split_ifs at h0 <;> omega
  · intro hst
    split_ifs at h0 <;> omega

/-- Admissible ports of a W job. -/
def Adm (s t pa pb : Cell) : Prop :=
  (col s = col t → col pa = 1 - col s ∧ col pb = 1 - col s) ∧ (col s ≠ col t → col pa ≠ col pb)

theorem wCover_adm {U V : ℕ} {s t pa pb : Cell} {z : ZRes} (hU : 4 ≤ U) (hV : 4 ≤ V)
    (he : U * V % 2 = 0) (hc : WCover U V s t pa pb z) : Adm s t pa pb := by
  unfold WCover at hc
  obtain ⟨z1, z2, f⟩ := z
  cases f
  · simp only [zJ, Bool.false_eq_true, ↓reduceIte] at hc
    exact cover2_adm hU hV he hc
  · simp only [zJ, ↓reduceIte] at hc
    have h := cover2_adm hU hV he hc
    exact ⟨fun e => ⟨(h.1 e).2, (h.1 e).1⟩, fun e => fun e2 => h.2 e e2.symm⟩

end StGilbert.Two
