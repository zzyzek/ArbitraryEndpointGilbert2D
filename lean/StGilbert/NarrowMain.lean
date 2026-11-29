/-
SPDX-License-Identifier: CC0-1.0
Dedicated to the public domain under CC0 1.0 Universal.
-/
import StGilbert.NarrowRuns

/-!
# The st-Gilbert path on every box with sides at least 4

`stgAny B s t`: the rules' path of `stgPath` when the long side is at most
9/4 times the short side; otherwise the long-box path `longPath` when the
short side is at least 20, the narrow path `narrowPath` when it is 4 to 19.

`stgAny_main`: on every box with both sides at least 4, for any two
distinct colour-compatible cells `s`, `t`, `stgAny B s t`

1. is a Hamiltonian path of the box from `s` to `t`;
2. has every straight run of at most 42 cells (at most 41 equal
   consecutive moves);
3. satisfies `u · |x − y|² ≤ (94 u + 197 (w + h)) · |S|` for every
   segment `S` with ends `x`, `y`, with `u` the short side (squared
   Euclidean distance), i.e. dilation at most `94 + 197 · (1 + aspect)`.

Boxes of aspect at most 9/4 have runs of at most 42 cells (22 cells when
both sides are at least 20, `stgPath_runs`) and dilation at most 56
(`stgPath_main`); boxes with short side at least 20 have runs of at most
24 cells (`stgAll_main`); narrow long boxes (short side 4 to 19) have runs
of at most 41 cells (`narrowPath_runs`).
-/

namespace StGilbert.Narrow

theorem narrowPath_runs {B : Box} {s t : Cell} (hU : 4 ≤ min B.w B.h) (hU19 : min B.w B.h ≤ 19)
    (hV : 10 ≤ max B.w B.h) (hs : B.mem s) (ht : B.mem t) (hst : s ≠ t) (hc : Compat B s t) :
    RunLE 40 (dirs (narrowPath B s t)) := by
  obtain ⟨eU, eV⟩ := Long.fU_lsw B
  have ms := ffr_mem (k := (false, false)) (sw := Long.lsw B) hs
  have mt := ffr_mem (k := (false, false)) (sw := Long.lsw B) ht
  have hne : ffr B (false, false) (Long.lsw B) s ≠ ffr B (false, false) (Long.lsw B) t := by
    intro e
    have := congrArg (fto B (false, false) (Long.lsw B)) e
    rw [fto_ffr hs, fto_ffr ht] at this
    exact hst this
  have hcf := Long.compat_ffr (false, false) (Long.lsw B) hs ht hc
  unfold narrowPath
  dsimp only
  split_ifs with hle
  · have r := nCan_facts (by rw [eU]; exact hU) (by rw [eU]; exact hU19) (by rw [eV]; exact hV) ms mt hne hcf hle
    have c := nCan_cover (by rw [eU]; exact hU) (by rw [eV]; exact hV) ms mt hne hcf hle
    exact (rbp_fto r (cover1_facts c).2.2).2.1
  · have r := nCan_facts (by rw [eU]; exact hU) (by rw [eU]; exact hU19) (by rw [eV]; exact hV) mt ms
      (Ne.symm hne) (compat_symm hcf) (by omega)
    have c := nCan_cover (by rw [eU]; exact hU) (by rw [eV]; exact hV) mt ms (Ne.symm hne)
      (compat_symm hcf) (by omega)
    exact (rbp_fto (rbp_reverse r) (by simpa using (cover1_facts c).2.2)).2.1

/-- In a box of short side `u`, every Hamiltonian path has
`u · d1(x, y)² ≤ u · (w + h) · |S|` for its segments. -/
theorem cover_dil_trivial {B : Box} {s t : Cell} {P : List Cell} (hc : Cover B [(s, t)] [P]) :
    ∀ S, S <:+: P → ∀ x y, S.head? = some x → S.getLast? = some y →
      d1 x y ^ 2 ≤ (B.w + B.h) * S.length := by
  intro S hS x y hx hy
  obtain ⟨-, hch, hmem⟩ := cover1_facts hc
  have hd : d1 x y + 1 ≤ B.w + B.h :=
    d1_box (hmem x (hS.subset (List.mem_of_mem_head? hx))) (hmem y (hS.subset (List.mem_of_getLast? hy)))
  have hlen : d1 x y + 1 ≤ S.length := chain_d1 (hch.infix hS) hx hy
  calc d1 x y ^ 2 = d1 x y * d1 x y := by ring
    _ ≤ (B.w + B.h) * S.length := Nat.mul_le_mul (by omega) (by omega)

end StGilbert.Narrow

namespace StGilbert

open Long Narrow

/-- The st-Gilbert path on every box with sides at least 4. -/
def stgAny (B : Box) (s t : Cell) : List Cell :=
  if 4 * B.w ≤ 9 * B.h ∧ 4 * B.h ≤ 9 * B.w then stgPath B s t
  else if 20 ≤ min B.w B.h then (longPath B s t).getD [] else narrowPath B s t

/-- **The st-Gilbert path on every box with sides at least 4**, between any
two distinct colour-compatible cells: a Hamiltonian path; every straight run
has at most 42 cells; every segment `S` with ends `x`, `y` has
`u · |x − y|² ≤ (94 u + 197 (w + h)) · |S|` (`u` the short side, squared
Euclidean distance). -/
theorem stgAny_main {B : Box} {s t : Cell} (hw : 4 ≤ B.w) (hh : 4 ≤ B.h) (hs : B.mem s)
    (ht : B.mem t) (hst : s ≠ t) (hc : Compat B s t) :
    Cover B [(s, t)] [stgAny B s t] ∧ RunLE 41 (dirs (stgAny B s t)) ∧
      ∀ S, S <:+: stgAny B s t → ∀ x y, S.head? = some x → S.getLast? = some y →
        ((min B.w B.h : ℕ) : ℤ) * (((x.1 : ℤ) - y.1) ^ 2 + ((x.2 : ℤ) - y.2) ^ 2) ≤
          (94 * ((min B.w B.h : ℕ) : ℤ) + 197 * ((B.w + B.h : ℕ) : ℤ)) * S.length := by
  unfold stgAny
  split_ifs with ha hl
  · obtain ⟨c, r, d⟩ := stgPath_main hw hh ha.1 ha.2 hs ht hst hc
    exact ⟨c, r.mono (by norm_num), fun S hS x y hx hy => dil_of_const (d S hS x y hx hy)⟩
  · have hV : 9 * min B.w B.h < 4 * max B.w B.h := by omega
    obtain ⟨P, hP⟩ := Option.isSome_iff_exists.1 (longPath_complete hl hV hs ht hst hc)
    rw [hP]
    simp only [Option.getD_some]
    exact ⟨longPath_sound hP, (longPath_runs hP).mono (by norm_num),
      fun S hS x y hx hy => dil_of_d2sq (longPath_dil hP S hS x y hx hy)⟩
  · have hU : 4 ≤ min B.w B.h := by omega
    have hU19 : min B.w B.h ≤ 19 := by omega
    have hV : 10 ≤ max B.w B.h := by omega
    have c := narrowPath_cover hU hV hs ht hst hc
    refine ⟨c, (narrowPath_runs hU hU19 hV hs ht hst hc).mono (by norm_num),
      fun S hS x y hx hy => dil_of_d1 ?_⟩
    have e := cover_dil_trivial c S hS x y hx hy
    calc min B.w B.h * d1 x y ^ 2 ≤ 19 * ((B.w + B.h) * S.length) := Nat.mul_le_mul hU19 e
      _ ≤ (94 * min B.w B.h + 197 * (B.w + B.h)) * S.length := dil_le_bound (by norm_num)

end StGilbert
