/-
SPDX-License-Identifier: CC0-1.0
Dedicated to the public domain under CC0 1.0 Universal.
-/
import StGilbert.LongSound
import StGilbert.RunsTwo

/-!
# Straight runs of long-box paths

Block bounds (`RBP p r q c`: first block, every block, last block, length
when constant; counted in moves) of the paths the long-box rules build:

* long corner jobs: `RunInv` (`RBP 9 19 9 0`, not constant);
* rings: `RBP 18 27 18 9`;
* long one-interior jobs: `RBP 18 28 19 9`;
* both ends interior: `RBP 28 37 28 19`.

A block across a junction has at most the last block of the first piece,
one move, and the first block of the second piece. The largest such sum is
at the cut across, where both halves may start at the cut cell with a
ring, whose first block is the block of a one-interior job at its interior
end (`18 + 1 + 18`). Bands reach 37 at a corner job (`27 + 1 + 9`).

Main theorem: `longPath_runs`, every block of equal moves of a path that
`longPath` returns has at most 37 moves, so every straight run has at most
38 cells.
-/

namespace StGilbert.Long

open StGilbert.Two

/-- Long corner jobs keep the corner-job bounds. -/
def GoodCR (go : Box → Cell → Cell → Option (List Cell)) : Prop :=
  ∀ B a b P, go B a b = some P → RunInv P

/-- Block bounds of the paths of a job function. -/
def GoodLR (p r q c : ℕ) (go : Box → Cell → Cell → Option (List Cell)) : Prop :=
  ∀ B a b P, go B a b = some P → RBP p r q c P

theorem runInv_fto {B : Box} {k : Bool × Bool} {sw : Bool} {P : List Cell} (h : RunInv P)
    (hP : ∀ x ∈ P, (boxO (fU B sw) (fV B sw)).mem x) : RunInv (P.map (fto B k sw)) :=
  h.mapDirs (fun x hx y hy => dvec_fto (hP x hx) (hP y hy)) (fdir_inj k sw)

theorem runInv_app {P Q : List Cell} (hP : RunInv P) (hQ : RunInv Q) : RunInv (P ++ Q) := by
  obtain ⟨u, hu⟩ := getLast?_some hP.ne_nil
  obtain ⟨v, hv⟩ := head?_some hQ.ne_nil
  exact hP.append hQ hu hv

/-- A mirror of the box at the origin keeps all block bounds. -/
theorem rbp_mirror {U V : ℕ} {k : Bool × Bool} {p r q c : ℕ} {P : List Cell} (h : RBP p r q c P)
    (hP : ∀ x ∈ P, (boxO U V).mem x) : RBP p r q c (P.map (ffr (boxO U V) k false)) := by
  rw [ffr_boxO]
  exact rbp_fto h (fun x hx => by simpa [fU, fV, boxO] using hP x hx)

/-! ## Long corner jobs -/

theorem lcCan_runs {go : Box → Cell → Cell → Option (List Cell)} (hgo : GoodCR go) {U V : ℕ}
    {a b : Cell} {P : List Cell} (h : lcCan go U V a b = some P) : RunInv P := by
  unfold lcCan at h
  by_cases hb : V ≤ b.2 + 2
  · simp only [hb, ↓reduceIte, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨P1, h1, P2, h2, rfl⟩ := h
    exact runInv_app (hgo _ _ _ _ h1) (hgo _ _ _ _ h2)
  · simp only [hb, ↓reduceIte, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨P1, h1, P2, h2, rfl⟩ := h
    exact runInv_app (hgo _ _ _ _ h1) (hgo _ _ _ _ h2)

theorem lcGo_runs : ∀ n, GoodCR (lcGo n) := by
  intro n
  induction n with
  | zero => intro B a b P h; simp [lcGo] at h
  | succ n ih =>
    intro B a b P h
    unfold lcGo at h
    split_ifs at h with h1 h2
    · simp only [Option.some.injEq] at h; subst h; exact stPath_runs h1
    · split at h
      · next k _ ha hb =>
        obtain ⟨Q, hQ, rfl⟩ := Option.map_eq_some_iff.1 h
        exact runInv_fto (lcCan_runs ih hQ) (cover1_facts (lcCan_sound (lcGo_sound n) hQ)).2.2
      · simp at h

/-! ## Two-path boxes and rings -/

theorem wAt_runs {n : ℕ} {M : Box} {k : Bool × Bool} {sw lp : Bool} {s t pa pb : Cell} {z : ZRes}
    (h : wAt n M k sw lp s t pa pb = some z) :
    RBP 11 16 10 5 z.1 ∧ RBP 10 16 11 5 z.2.1 ∧ z.1 ≠ [] ∧ z.2.1 ≠ [] := by
  unfold wAt at h
  split_ifs at h with hg
  obtain ⟨z0, hz0, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨n1, n2, -, -, m1, m2⟩ := wcover_facts (wGo_sound n _ _ _ _ _ _ _ _ hz0)
  obtain ⟨r1, r2⟩ := wGo_runs n _ _ _ _ _ _ _ _ hz0
  refine ⟨rbp_fto r1 m1, rbp_fto r2 m2, ?_, ?_⟩
  · simpa [wBack] using n1
  · simpa [wBack] using n2

theorem ringJoin_runs {z : ZRes} {Q : List Cell} (h1 : RBP 11 16 10 5 z.1)
    (h2 : RBP 10 16 11 5 z.2.1) (n1 : z.1 ≠ []) (n2 : z.2.1 ≠ []) (hQ : RunInv Q) :
    RBP 11 16 11 6 (ringJoin z Q) := by
  have key : ∀ Q' : List Cell, RunInv Q' → RBP 11 16 11 6 (z.1 ++ Q' ++ z.2.1) := by
    intro Q' hQ'
    have a := rbp_xc h1 hQ' n1 hQ'.ne_nil
    have b := rbp_xx a h2 (append_ne_nil n1) n2
    exact b.mono (by omega) (by omega) (by omega) (by omega)
  unfold ringJoin
  split_ifs
  · exact key _ hQ.reverse
  · exact key _ hQ

theorem ringO_runs {n W ws y0 H V : ℕ} {s t : Cell} {P : List Cell}
    (h : ringO n W ws y0 H V s t = some P) : RBP 11 16 11 6 P := by
  unfold ringO at h
  dsimp only at h
  split_ifs at h with hg
  obtain ⟨pa, -, h⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨pb, -, h⟩ := List.exists_of_findSome?_eq_some h
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨z, hz, h⟩ := h
  obtain ⟨ry, -, h⟩ := List.exists_of_findSome?_eq_some h
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨PS, hPS, PA, hPA, rfl⟩ := h
  obtain ⟨r1, r2, n1, n2⟩ := wAt_runs hz
  exact ringJoin_runs r1 r2 n1 n2 (runInv_app (lcGo_runs n _ _ _ _ hPS) (lcGo_runs n _ _ _ _ hPA))

theorem ringP_runs {n W ws a H V : ℕ} {s t : Cell} {P : List Cell}
    (h : ringP n W ws a H V s t = some P) : RBP 11 16 11 6 P := by
  unfold ringP at h
  dsimp only at h
  split_ifs at h with hg
  obtain ⟨pa, -, h⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨pb, -, h⟩ := List.exists_of_findSome?_eq_some h
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨z, hz, h⟩ := h
  obtain ⟨dy, -, h⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨sy, -, h⟩ := List.exists_of_findSome?_eq_some h
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨PD, hPD, PS, hPS, PA, hPA, rfl⟩ := h
  obtain ⟨r1, r2, n1, n2⟩ := wAt_runs hz
  exact ringJoin_runs r1 r2 n1 n2 (runInv_app (runInv_app (lcGo_runs n _ _ _ _ hPA).reverse
    (lcGo_runs n _ _ _ _ hPS).reverse) (lcGo_runs n _ _ _ _ hPD).reverse)

/-! ## Long one-interior jobs -/

theorem lsCan_runs {lc ls : Box → Cell → Cell → Option (List Cell)} (hlc : GoodS lc)
    (hlcr : GoodCR lc) (hls : GoodS ls) {p r q c : ℕ} (hlsr : GoodLR p r q c ls)
    {n U V : ℕ} {p0 x : Cell} {P : List Cell} (h : lsCan lc ls n U V p0 x = some P) :
    RBP 11 (max 17 (max r (p + 6))) (max 12 (max q (c + 6))) 6 P := by
  unfold lsCan at h
  dsimp only at h
  by_cases hg : (boxO U V).mem p0 ∧ (boxO U V).mem x
  swap
  · simp only [hg, not_false_eq_true, ↓reduceIte, reduceCtorEq] at h
  simp only [hg, and_self, not_true_eq_false, ↓reduceIte] at h
  obtain ⟨hp, hx⟩ := hg
  simp only [Option.orElse_eq_some] at h
  rcases h with h | ⟨-, h | ⟨-, h | ⟨-, h | ⟨-, h⟩⟩⟩⟩
  · -- x next to a corner
    split_ifs at h
    exact (rbp_of_runInv (hlcr _ _ _ _ h)).mono (by omega) (by omega) (by omega) (by omega)
  · -- top part
    obtain ⟨ht, -, h⟩ := List.exists_of_findSome?_eq_some h
    split_ifs at h with hc
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨P1, h1, P2, h2, rfl⟩ := h
    have r1 := hlcr _ _ _ _ h1
    have := rbp_cx r1 (onePath_runs h2) r1.ne_nil (cover1_facts (onePath_sound h2)).1
    exact this.mono (by omega) (by omega) (by omega) (by omega)
  · -- ring with p in the two-path box
    obtain ⟨ws, -, h⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨dh, -, h⟩ := List.exists_of_findSome?_eq_some h
    split_ifs at h with hc
    exact (ringO_runs h).mono (by omega) (by omega) (by omega) (by omega)
  · -- ring with a corner job below the two-path box
    obtain ⟨Q, hQ, rfl⟩ := Option.map_eq_some_iff.1 h
    have key : ∀ p' x' : Cell,
        ((wsL U).findSome? fun ws => [0, 1].findSome? fun dh => [0, 1].findSome? fun da =>
          if clampN (x'.2 - (U - ws + dh) / 2) (max 8 ((U + 2) / 3)) (V - 4 - (U - ws + dh)) + da ≤ x'.2 ∧
              x'.2 < clampN (x'.2 - (U - ws + dh) / 2) (max 8 ((U + 2) / 3)) (V - 4 - (U - ws + dh)) +
                da + (U - ws + dh) ∧
              clampN (x'.2 - (U - ws + dh) / 2) (max 8 ((U + 2) / 3)) (V - 4 - (U - ws + dh)) +
                da + (U - ws + dh) + abL U ≤ V then
            [0, 1].findSome? fun ex =>
              (lc ⟨0, 0, U, clampN (x'.2 - (U - ws + dh) / 2) (max 8 ((U + 2) / 3))
                  (V - 4 - (U - ws + dh)) + da⟩ p'
                  (ex, clampN (x'.2 - (U - ws + dh) / 2) (max 8 ((U + 2) / 3)) (V - 4 - (U - ws + dh)) +
                    da - 1)).bind fun P0 =>
                (ringO n (U - ws) ws (clampN (x'.2 - (U - ws + dh) / 2) (max 8 ((U + 2) / 3))
                    (V - 4 - (U - ws + dh)) + da) (U - ws + dh) V
                    (ex, clampN (x'.2 - (U - ws + dh) / 2) (max 8 ((U + 2) / 3)) (V - 4 - (U - ws + dh)) +
                      da) x').map fun P1 => P0 ++ P1
          else none) = some Q → RBP 5 17 12 0 Q ∧ ∀ y ∈ Q, (boxO U V).mem y := by
      rintro p' x' hq
      obtain ⟨ws, -, hq⟩ := List.exists_of_findSome?_eq_some hq
      obtain ⟨dh, -, hq⟩ := List.exists_of_findSome?_eq_some hq
      obtain ⟨da, -, hq⟩ := List.exists_of_findSome?_eq_some hq
      generalize clampN (x'.2 - (U - ws + dh) / 2) (max 8 ((U + 2) / 3)) (V - 4 - (U - ws + dh)) + da = a
        at hq
      split_ifs at hq with hc
      obtain ⟨ex, -, hq⟩ := List.exists_of_findSome?_eq_some hq
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hq
      obtain ⟨P0, h0, P1, h1, rfl⟩ := hq
      have r0 := hlcr _ _ _ _ h0
      obtain ⟨n1, -, m1⟩ := cover1_facts (ringO_sound h1)
      have g1 := ringO_guard h1
      obtain ⟨-, -, m0⟩ := cover1_facts (hlc _ _ _ _ h0)
      refine ⟨(rbp_cx r0 (ringO_runs h1) r0.ne_nil n1).mono (by omega) (by omega) (by omega)
        (by omega), ?_⟩
      intro y hy
      rcases List.mem_append.1 hy with hy | hy
      · have := m0 y hy; simp only [Box.mem] at this; simp only [boxO, Box.mem]; omega
      · have := m1 y hy; simp only [Box.mem] at this; simp only [boxO, Box.mem]; omega
    by_cases hm : U / 2 ≤ x.1
    · simp only [hm, decide_true, ↓reduceIte] at hQ ⊢
      obtain ⟨r, m⟩ := key _ _ hQ
      exact (rbp_mirror r m).mono (by omega) (by omega) (by omega) (by omega)
    · simp only [hm, decide_false, Bool.false_eq_true, ↓reduceIte] at hQ ⊢
      exact (key _ _ hQ).1.mono (by omega) (by omega) (by omega) (by omega)
  · -- column split
    obtain ⟨c0, -, h⟩ := List.exists_of_findSome?_eq_some h
    split_ifs at h with hc
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨P1, h1, P2, h2, rfl⟩ := h
    have r1 := hlcr _ _ _ _ h1
    have := rbp_cx r1 (hlsr _ _ _ _ h2) r1.ne_nil (cover1_facts (hls _ _ _ _ h2)).1
    exact this.mono (by omega) (by omega) (by omega) (by omega)

theorem lsGo1_runs : ∀ n, GoodLR 11 17 12 6 (lsGo1 n) := by
  intro n B p x P h
  cases n with
  | zero => simp [lsGo1] at h
  | succ n =>
    simp only [lsGo1] at h
    split_ifs at h with h1 h2
    · exact (onePath_runs h).mono (by omega) (by omega) (by omega) (by omega)
    · split at h
      · simp at h
      · next k hk =>
        obtain ⟨Q, hQ, rfl⟩ := Option.map_eq_some_iff.1 h
        have hn : GoodS (fun _ _ _ => (none : Option (List Cell))) := fun _ _ _ _ h0 => by simp at h0
        have hr := lsCan_runs (lcGo_sound (n + 1)) (lcGo_runs (n + 1)) hn (p := 0) (r := 0) (q := 0)
          (c := 0) (fun _ _ _ _ h0 => by simp at h0) hQ
        have cQ := lsCan_sound (lcGo_sound (n + 1)) hn hQ
        exact (rbp_fto hr (cover1_facts cQ).2.2).mono (by omega) (by omega) (by omega) (by omega)

theorem lsGo_runs : ∀ n, GoodLR 11 17 12 6 (lsGo n) := by
  intro n B p x P h
  cases n with
  | zero => simp [lsGo] at h
  | succ n =>
    simp only [lsGo] at h
    split_ifs at h with h1 h2
    · exact (onePath_runs h).mono (by omega) (by omega) (by omega) (by omega)
    · split at h
      · simp at h
      · next k hk =>
        obtain ⟨Q, hQ, rfl⟩ := Option.map_eq_some_iff.1 h
        have hr := lsCan_runs (lcGo_sound (n + 1)) (lcGo_runs (n + 1)) (lsGo1_sound n) (lsGo1_runs n) hQ
        have cQ := lsCan_sound (lcGo_sound (n + 1)) (lsGo1_sound n) hQ
        exact (rbp_fto hr (cover1_facts cQ).2.2).mono (by omega) (by omega) (by omega) (by omega)

/-! ## Both ends interior -/

theorem ltSplit_runs {n U V : ℕ} {s t : Cell} {P : List Cell} (h : ltSplit n U V s t = some P) :
    RBP 18 23 18 13 P := by
  unfold ltSplit at h
  dsimp only at h
  obtain ⟨Q, hQ, rfl⟩ := Option.map_eq_some_iff.1 h
  generalize hlo : (if s.2 ≤ t.2 then s else t) = lo at hQ
  generalize hhi : (if s.2 ≤ t.2 then t else s) = hi at hQ
  have key : RBP 18 23 18 13 Q := by
    obtain ⟨m, -, hQ⟩ := List.exists_of_findSome?_eq_some hQ
    split_ifs at hQ with hc
    obtain ⟨jx, -, hQ⟩ := List.exists_of_findSome?_eq_some hQ
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hQ
    obtain ⟨P1, h1, P2, h2, rfl⟩ := hQ
    have r1 := rbp_reverse (lsGo_runs n _ _ _ _ h1)
    have r2 := lsGo_runs n _ _ _ _ h2
    have n1 := reverse_ne_nil (cover1_facts (lsGo_sound n _ _ _ _ h1)).1
    have n2 := (cover1_facts (lsGo_sound n _ _ _ _ h2)).1
    exact (rbp_xx r1 r2 n1 n2).mono (by omega) (by omega) (by omega) (by omega)
  split_ifs
  · exact key
  · exact rbp_reverse key

theorem bandCan_runs {n U V : ℕ} {s t : Cell} {P : List Cell} (h : bandCan n U V s t = some P) :
    RBP 18 23 18 13 P := by
  unfold bandCan at h
  dsimp only at h
  obtain ⟨dh, -, h⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨da, -, h⟩ := List.exists_of_findSome?_eq_some h
  generalize max 4 (if min s.2 t.2 ≤ max 8 ((U + 2) / 3) then max (max s.2 t.2 + 1) (U / 3)
    else max (max s.2 t.2 - min s.2 t.2 + 1) (U / 3)) + dh = H at h
  generalize (if min s.2 t.2 ≤ max 8 ((U + 2) / 3) then 0 else clampN (min s.2 t.2 -
    (H - (max s.2 t.2 - min s.2 t.2 + 1)) / 2) (max 8 ((U + 2) / 3)) (V - 4 - H) + da) = a at h
  split_ifs at h with hbad ha
  · generalize max 4 ((H + 2) / 3) = cw at h
    obtain ⟨d1, -, h⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨d2, -, h⟩ := List.exists_of_findSome?_eq_some h
    generalize max (max (s.1 + 1) cw) (min (U / 3) (t.1 - cw)) + d1 = c1 at h
    split_ifs at h with hb2
    obtain ⟨u, -, h⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨v, -, h⟩ := List.exists_of_findSome?_eq_some h
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨P1, h1, P2, h2, P3, h3, rfl⟩ := h
    have r1 := rbp_reverse (onePath_runs h1)
    have r2 := lcGo_runs n _ _ _ _ h2
    have n1 := reverse_ne_nil (cover1_facts (onePath_sound h1)).1
    have n3 := (cover1_facts (onePath_sound h3)).1
    have a1 := rbp_xc r1 r2 n1 r2.ne_nil
    have a2 := rbp_xx a1 (onePath_runs h3) (append_ne_nil n1) n3
    exact a2.mono (by omega) (by omega) (by omega) (by omega)
  · generalize max 4 ((H + 2) / 3) = cw at h
    obtain ⟨d1, -, h⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨d2, -, h⟩ := List.exists_of_findSome?_eq_some h
    generalize max (max (s.1 + 1) cw) (min (U / 3) (t.1 - cw)) + d1 = c1 at h
    generalize min (min t.1 (U - cw)) (max (U - U / 3) (c1 + cw)) - d2 = c2 at h
    split_ifs at h with hb2
    obtain ⟨u, -, h⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨v, -, h⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨z, -, h⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨y, -, h⟩ := List.exists_of_findSome?_eq_some h
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨P1, h1, P2, h2, P3, h3, P4, h4, P5, h5, rfl⟩ := h
    have r1 := rbp_reverse (onePath_runs h1)
    have r2 := lsGo_runs n _ _ _ _ h2
    have r3 := cGo_runs h3
    have r4 := rbp_reverse (lsGo_runs n _ _ _ _ h4)
    have r5 := onePath_runs h5
    have n1 := reverse_ne_nil (cover1_facts (onePath_sound h1)).1
    have n2 := (cover1_facts (lsGo_sound n _ _ _ _ h2)).1
    have n4 := reverse_ne_nil (cover1_facts (lsGo_sound n _ _ _ _ h4)).1
    have n5 := (cover1_facts (onePath_sound h5)).1
    have a1 := rbp_xx r1 r2 n1 n2
    have a2 := rbp_xc a1 r3 (append_ne_nil n1) r3.ne_nil
    have a3 := rbp_xx a2 r4 (append_ne_nil (append_ne_nil n1)) n4
    have a4 := rbp_xx a3 r5 (append_ne_nil (append_ne_nil (append_ne_nil n1))) n5
    exact a4.mono (by omega) (by omega) (by omega) (by omega)

theorem ringCan_runs {n U V : ℕ} {s t : Cell} {P : List Cell} (h : ringCan n U V s t = some P) :
    RBP 11 16 11 6 P := by
  unfold ringCan at h
  dsimp only at h
  obtain ⟨ws, -, h⟩ := List.exists_of_findSome?_eq_some h
  split_ifs at h with hw
  simp only [Option.orElse_eq_some] at h
  rcases h with h | ⟨-, h⟩
  · obtain ⟨dh, -, h⟩ := List.exists_of_findSome?_eq_some h
    split_ifs at h with hc
    exact ringO_runs h
  · obtain ⟨dh, -, h⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨da, -, h⟩ := List.exists_of_findSome?_eq_some h
    split_ifs at h <;> exact ringP_runs h

theorem bandPart_runs {n U V : ℕ} {f1 f2 : Cell} {Q : List Cell}
    (h : (if f1.1 < f2.1 then bandCan n U V f1 f2
      else if f2.1 < f1.1 then (bandCan n U V f2 f1).map List.reverse else none) = some Q) :
    RBP 18 23 18 13 Q := by
  split_ifs at h with ha hb
  · exact bandCan_runs h
  · obtain ⟨R, hR, rfl⟩ := Option.map_eq_some_iff.1 h
    exact rbp_reverse (bandCan_runs hR)

theorem ringPart_runs {n U V : ℕ} {f1 f2 : Cell} {Q : List Cell}
    (h : ([false, true].findSome? fun sd =>
         if sd then (ringCan n U V (ffr (boxO U V) (true, false) false f1)
            (ffr (boxO U V) (true, false) false f2)).map (List.map (ffr (boxO U V) (true, false) false))
         else ringCan n U V f1 f2) = some Q) :
    RBP 11 16 11 6 Q := by
  obtain ⟨sd, -, h⟩ := List.exists_of_findSome?_eq_some h
  split_ifs at h with hsd
  · obtain ⟨R, hR, rfl⟩ := Option.map_eq_some_iff.1 h
    exact rbp_mirror (ringCan_runs hR) (cover1_facts (ringCan_sound hR)).2.2
  · exact ringCan_runs h

theorem ltCan_runs {n U V : ℕ} {s t : Cell} {P : List Cell} (h : ltCan n U V s t = some P) :
    RBP 18 23 18 13 P := by
  have hb : ∀ Q : List Cell, RBP 18 23 18 13 Q → RBP 18 23 18 13 Q :=
    fun Q hQ => hQ.mono (by omega) (by omega) (by omega) (by omega)
  have hr : ∀ Q : List Cell, RBP 11 16 11 6 Q → RBP 18 23 18 13 Q :=
    fun Q hQ => hQ.mono (by omega) (by omega) (by omega) (by omega)
  unfold ltCan at h
  dsimp only at h
  by_cases hg : (boxO U V).mem s ∧ (boxO U V).mem t
  swap
  · simp only [hg, not_false_eq_true, ↓reduceIte, reduceCtorEq] at h
  simp only [hg, and_self, not_true_eq_false, ↓reduceIte] at h
  obtain ⟨hs, ht⟩ := hg
  simp only [Option.orElse_eq_some] at h
  rcases h with h | ⟨-, h⟩
  · exact ltSplit_runs h
  · obtain ⟨fl, -, h⟩ := List.exists_of_findSome?_eq_some h
    simp only [Option.orElse_eq_some] at h
    cases fl
    · simp only [Bool.false_eq_true, ↓reduceIte, Option.map_id'] at h
      rcases h with h | ⟨-, h⟩
      · exact hb _ (bandPart_runs h)
      · exact hr _ (ringPart_runs h)
    · simp only [↓reduceIte] at h
      rcases h with h | ⟨-, h⟩
      · obtain ⟨Q, hQ, rfl⟩ := Option.map_eq_some_iff.1 h
        exact hb _ (rbp_mirror (bandPart_runs hQ) (cover1_facts (bandPart_sound hQ)).2.2)
      · obtain ⟨Q, hQ, rfl⟩ := Option.map_eq_some_iff.1 h
        have hs' : (boxO U V).mem (ffr (boxO U V) (false, true) false s) :=
          ffr_mem (B := boxO U V) (k := (false, true)) (sw := false) hs
        have ht' : (boxO U V).mem (ffr (boxO U V) (false, true) false t) :=
          ffr_mem (B := boxO U V) (k := (false, true)) (sw := false) ht
        exact hr _ (rbp_mirror (ringPart_runs hQ) (cover1_facts (ringPart_sound hs' ht' hQ)).2.2)

theorem ltGo_runs {B : Box} {s t : Cell} {P : List Cell} (h : ltGo B s t = some P) :
    RBP 18 23 18 13 P := by
  unfold ltGo at h
  dsimp only at h
  by_cases hg : B.mem s ∧ B.mem t
  swap
  · simp only [hg, not_false_eq_true, ↓reduceIte, reduceCtorEq] at h
  simp only [hg, and_self, not_true_eq_false, ↓reduceIte] at h
  obtain ⟨Q, hQ, rfl⟩ := Option.map_eq_some_iff.1 h
  exact rbp_fto (ltCan_runs hQ) (cover1_facts (ltCan_sound hQ)).2.2

/-- **Straight runs of long-box paths**: every block of equal consecutive
moves of a path that `longPath` returns has at most 23 moves, so every
straight run has at most 24 cells. -/
theorem longPath_runs {B : Box} {s t : Cell} {P : List Cell} (h : longPath B s t = some P) :
    RunLE 23 (dirs P) := by
  unfold longPath at h
  split_ifs at h with h1 h2
  · exact (lsGo_runs _ _ _ _ _ h).2.1.mono (by omega)
  · obtain ⟨Q, hQ, rfl⟩ := Option.map_eq_some_iff.1 h
    exact (rbp_reverse (lsGo_runs _ _ _ _ _ hQ)).2.1.mono (by omega)
  · exact (ltGo_runs h).2.1

end StGilbert.Long
