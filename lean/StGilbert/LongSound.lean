/-
SPDX-License-Identifier: CC0-1.0
Dedicated to the public domain under CC0 1.0 Universal.
-/
import StGilbert.Long
import StGilbert.TwoTSound

/-!
# Long boxes: soundness

Every path the long layer returns is a Hamiltonian path of its box between
the given ends (`lcGo_sound`, `wAt_sound`, `ringO_sound`, `ringP_sound`, and
in the second part the one-interior and two-interior jobs).
-/

namespace StGilbert.Long

open StGilbert.Two

/-! ## Helpers -/

theorem pickC_snd (x x' y k : ℕ) : (pickC (x, y) (x', y) k).2 = y := by
  unfold pickC; split_ifs <;> rfl

theorem pickC_fst (x y y' k : ℕ) : (pickC (x, y) (x, y') k).1 = x := by
  unfold pickC; split_ifs <;> rfl

/-- A cover in the frame of `B`, moved back to `B`. -/
theorem frame_back {B : Box} {k : Bool × Bool} {sw : Bool} {a b : Cell} {P : List Cell}
    (ha : B.mem a) (hb : B.mem b)
    (h : Cover (boxO (fU B sw) (fV B sw)) [(ffr B k sw a, ffr B k sw b)] [P]) :
    Cover B [(a, b)] [P.map (fto B k sw)] := by
  have h2 := Cover.frame k sw h
  simpa only [List.map_cons, List.map_nil, fto_ffr ha, fto_ffr hb] using h2

/-- A cut across `[0, U) × [0, V)` at `m`. -/
theorem cut_y {U V m : ℕ} (hm : m ≤ V) :
    (∀ p, (boxO U V).mem p ↔ (⟨0, 0, U, m⟩ : Box).mem p ∨ (⟨0, m, U, V - m⟩ : Box).mem p) ∧
    (∀ p, (⟨0, 0, U, m⟩ : Box).mem p → ¬ (⟨0, m, U, V - m⟩ : Box).mem p) := by
  refine ⟨fun p => ?_, fun p => ?_⟩ <;> simp only [boxO, Box.mem] <;> omega

/-- A cut along `[0, U) × [0, V)` at `c`. -/
theorem cut_x {U V c : ℕ} (hc : c ≤ U) :
    (∀ p, (boxO U V).mem p ↔ (⟨0, 0, c, V⟩ : Box).mem p ∨ (⟨c, 0, U - c, V⟩ : Box).mem p) ∧
    (∀ p, (⟨0, 0, c, V⟩ : Box).mem p → ¬ (⟨c, 0, U - c, V⟩ : Box).mem p) := by
  refine ⟨fun p => ?_, fun p => ?_⟩ <;> simp only [boxO, Box.mem] <;> omega

/-! ## Long corner jobs -/

theorem lcCan_sound {go : Box → Cell → Cell → Option (List Cell)} (hgo : GoodS go) {U V : ℕ}
    {a b : Cell} {P : List Cell} (h : lcCan go U V a b = some P) : Cover (boxO U V) [(a, b)] [P] := by
  unfold lcCan at h
  by_cases hb : V ≤ b.2 + 2
  · simp only [hb, ↓reduceIte] at h
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨P1, h1, P2, h2, rfl⟩ := h
    generalize (if U % 2 = 1 then V / 2 - V / 2 % 2 else V / 2) = m at h1 h2
    generalize (if b.1 ≤ 1 then 0 else U - 2) = jx at h1 h2
    generalize hj : pickC (jx, m - 1) (jx + 1, m - 1) (needC ⟨0, 0, U, m⟩ a) = j at h1 h2
    have hj2 : j.2 = m - 1 := by rw [← hj]; exact pickC_snd _ _ _ _
    have c1 := hgo _ _ _ _ h1
    have c2 := hgo _ _ _ _ h2
    have m1 := c1.start_mem.2
    have m2 := c2.start_mem.1
    simp only [Box.mem] at m1 m2
    obtain ⟨hp, hd⟩ := cut_y (U := U) (show m ≤ V by omega)
    exact glue2 c1 c2 hp hd (by unfold Adj; omega)
  · simp only [hb, ↓reduceIte] at h
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨P1, h1, P2, h2, rfl⟩ := h
    generalize (if V % 2 = 1 then U / 2 - U / 2 % 2 else U / 2) = c at h1 h2
    generalize hj : pickC (c - 1, V - 1) (c - 1, V - 2) (needC ⟨0, 0, c, V⟩ a) = j at h1 h2
    have hj1 : j.1 = c - 1 := by rw [← hj]; exact pickC_fst _ _ _ _
    have c1 := hgo _ _ _ _ h1
    have c2 := hgo _ _ _ _ h2
    have m1 := c1.start_mem.2
    have m2 := c2.start_mem.1
    simp only [Box.mem] at m1 m2
    obtain ⟨hp, hd⟩ := cut_x (V := V) (show c ≤ U by omega)
    exact glue2 c1 c2 hp hd (by unfold Adj; omega)

theorem lcGo_sound : ∀ n, GoodS (lcGo n) := by
  intro n
  induction n with
  | zero => intro B a b P h; simp [lcGo] at h
  | succ n ih =>
    intro B a b P h
    unfold lcGo at h
    split_ifs at h with h1 h2
    · simp only [Option.some.injEq] at h; subst h; exact stPath_cover h1
    · split at h
      · next k _ ha hb =>
        obtain ⟨Q, hQ, rfl⟩ := Option.map_eq_some_iff.1 h
        exact frame_back (nearK_spec ha).1 (nearK_spec hb).1 (lcCan_sound ih hQ)
      · simp at h

/-! ## Two-path boxes -/

theorem zJ_map (g : Cell → Cell) (f : Bool) (s t pa pb : Cell) :
    (zJ f s t pa pb).map (fun e => (g e.1, g e.2)) = zJ f (g s) (g t) (g pa) (g pb) := by
  cases f <;> simp [zJ]

theorem wAt_sound {n : ℕ} {M : Box} {k : Bool × Bool} {sw lp : Bool} {s t pa pb : Cell} {z : ZRes}
    (h : wAt n M k sw lp s t pa pb = some z) : Cover M (zJ z.2.2 s t pa pb) [z.1, z.2.1] := by
  unfold wAt at h
  split_ifs at h with hg
  obtain ⟨hs, ht, ha, hb⟩ := hg
  obtain ⟨z0, hz0, rfl⟩ := Option.map_eq_some_iff.1 h
  have c0 := wGo_sound n _ _ _ _ _ _ _ _ hz0
  have c1 := Cover.frame k sw c0
  rw [zJ_map, fto_ffr hs, fto_ffr ht, fto_ffr ha, fto_ffr hb] at c1
  simpa [wBack] using c1

/-! ## Rings -/

theorem ringJoin_cover {B L S M A : Box} {s t pa pb q0 q1 r0 r1 : Cell} {z : ZRes}
    {PS PA : List Cell}
    (hM : Cover M (zJ z.2.2 s t pa pb) [z.1, z.2.1])
    (hS : Cover S [(q0, q1)] [PS]) (hA : Cover A [(r0, r1)] [PA])
    (hL : ∀ p, L.mem p ↔ M.mem p ∨ A.mem p) (hLd : ∀ p, M.mem p → ¬ A.mem p)
    (hB : ∀ p, B.mem p ↔ L.mem p ∨ S.mem p) (hBd : ∀ p, L.mem p → ¬ S.mem p)
    (h1 : Adj pa q0) (h2 : Adj q1 r0) (h3 : Adj r1 pb) :
    Cover B [(s, t)] [ringJoin z (PS ++ PA)] := by
  unfold ringJoin
  cases hz : z.2.2
  · rw [hz] at hM
    simp only [zJ, Bool.false_eq_true, ↓reduceIte] at hM
    have hL2 := gluePeel1 hM hA hL hLd h3
    have := glue3 hL2 hS hB hBd h1 h2
    simpa only [Bool.false_eq_true, ↓reduceIte, List.append_assoc] using this
  · rw [hz] at hM
    simp only [zJ, ↓reduceIte] at hM
    have hL2 := gluePeel2 hM hA hL hLd h3.symm
    have := glue3 hL2 hS.reverse hB hBd h2.symm h1.symm
    simpa only [↓reduceIte, List.reverse_append, List.append_assoc] using this

theorem ringO_sound {n W ws y0 H V : ℕ} {s t : Cell} {P : List Cell}
    (h : ringO n W ws y0 H V s t = some P) : Cover ⟨0, y0, W + ws, V - y0⟩ [(s, t)] [P] := by
  unfold ringO at h
  dsimp only at h
  split_ifs at h with hg
  obtain ⟨pa, hpa, h⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨pb, hpb, h⟩ := List.exists_of_findSome?_eq_some h
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨z, hz, h⟩ := h
  obtain ⟨ry, hry, h⟩ := List.exists_of_findSome?_eq_some h
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨PS, hPS, PA, hPA, rfl⟩ := h
  have cM := wAt_sound hz
  have cS := lcGo_sound n _ _ _ _ hPS
  have cA := lcGo_sound n _ _ _ _ hPA
  have mS := cS.start_mem
  have mA := cA.start_mem
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpa hpb hry
  simp only [Box.mem] at mS mA
  refine ringJoin_cover (L := ⟨0, y0, W, V - y0⟩) cM cS cA ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro p; simp only [Box.mem]; omega
  · intro p; simp only [Box.mem]; omega
  · intro p; simp only [Box.mem]; omega
  · intro p; simp only [Box.mem]; omega
  · unfold Adj; rcases hpa with rfl | rfl <;> simp <;> omega
  · unfold Adj; omega
  · unfold Adj; rcases hpb with rfl | rfl <;> simp <;> omega

theorem ringJoinP_cover {B Lc MA M D S A : Box} {s t pa pb d0 d1 s0 s1 a0 a1 : Cell} {z : ZRes}
    {PD PS PA : List Cell}
    (hM : Cover M (zJ z.2.2 s t pa pb) [z.1, z.2.1])
    (hD : Cover D [(d0, d1)] [PD]) (hS : Cover S [(s0, s1)] [PS]) (hA : Cover A [(a0, a1)] [PA])
    (hMA : ∀ p, MA.mem p ↔ M.mem p ∨ A.mem p) (hMAd : ∀ p, M.mem p → ¬ A.mem p)
    (hL : ∀ p, Lc.mem p ↔ MA.mem p ∨ D.mem p) (hLd : ∀ p, MA.mem p → ¬ D.mem p)
    (hB : ∀ p, B.mem p ↔ Lc.mem p ∨ S.mem p) (hBd : ∀ p, Lc.mem p → ¬ S.mem p)
    (e1 : Adj pb d0) (e2 : Adj d1 s0) (e3 : Adj s1 a0) (e4 : Adj a1 pa) :
    Cover B [(s, t)] [ringJoin z (PA.reverse ++ PS.reverse ++ PD.reverse)] := by
  unfold ringJoin
  cases hz : z.2.2
  · rw [hz] at hM
    simp only [zJ, Bool.false_eq_true, ↓reduceIte] at hM
    have h1 := gluePeel2 hM hA hMA hMAd e4.symm
    have h2 := gluePeel1 h1 hD.reverse hL hLd e1.symm
    have h3 := glue3 h2 hS.reverse hB hBd e3.symm e2.symm
    simpa only [Bool.false_eq_true, ↓reduceIte, List.append_assoc] using h3
  · rw [hz] at hM
    simp only [zJ, ↓reduceIte] at hM
    have h1 := gluePeel1 hM hA hMA hMAd e4
    have h2 := gluePeel2 h1 hD.reverse hL hLd e1
    have h3 := glue3 h2 hS hB hBd e2 e3
    simpa only [↓reduceIte, List.reverse_append, List.reverse_reverse, List.append_assoc] using h3

theorem ringO_guard {n W ws y0 H V : ℕ} {s t : Cell} {P : List Cell}
    (h : ringO n W ws y0 H V s t = some P) : 4 ≤ W ∧ 4 ≤ ws ∧ 4 ≤ H ∧ y0 + H + 4 ≤ V := by
  unfold ringO at h
  dsimp only at h
  split_ifs at h with hg
  exact ⟨hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.1⟩

theorem ringP_guard {n W ws a H V : ℕ} {s t : Cell} {P : List Cell}
    (h : ringP n W ws a H V s t = some P) : 4 ≤ W ∧ 4 ≤ ws ∧ 4 ≤ a ∧ 4 ≤ H ∧ a + H + 4 ≤ V := by
  unfold ringP at h
  dsimp only at h
  split_ifs at h with hg
  exact ⟨hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.1, hg.2.2.2.2.1⟩

theorem ringP_sound {n W ws a H V : ℕ} {s t : Cell} {P : List Cell}
    (h : ringP n W ws a H V s t = some P) : Cover ⟨0, 0, W + ws, V⟩ [(s, t)] [P] := by
  unfold ringP at h
  dsimp only at h
  split_ifs at h with hg
  obtain ⟨pa, hpa, h⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨pb, hpb, h⟩ := List.exists_of_findSome?_eq_some h
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨z, hz, h⟩ := h
  obtain ⟨dy, hdy, h⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨sy, hsy, h⟩ := List.exists_of_findSome?_eq_some h
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨PD, hPD, PS, hPS, PA, hPA, rfl⟩ := h
  have cM := wAt_sound hz
  have cD := lcGo_sound n _ _ _ _ hPD
  have cS := lcGo_sound n _ _ _ _ hPS
  have cA := lcGo_sound n _ _ _ _ hPA
  have mD := cD.start_mem
  have mS := cS.start_mem
  have mA := cA.start_mem
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpa hpb hdy hsy
  simp only [Box.mem] at mD mS mA
  refine ringJoinP_cover (MA := ⟨0, a, W, V - a⟩) (Lc := ⟨0, 0, W, V⟩) cM cD cS cA
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro p; simp only [Box.mem]; omega
  · intro p; simp only [Box.mem]; omega
  · intro p; simp only [Box.mem]; omega
  · intro p; simp only [Box.mem]; omega
  · intro p; simp only [Box.mem]; omega
  · intro p; simp only [Box.mem]; omega
  · unfold Adj; rcases hpb with rfl | rfl <;> simp <;> omega
  · unfold Adj; omega
  · unfold Adj; omega
  · unfold Adj; rcases hpa with rfl | rfl <;> simp <;> omega

/-! ## More glue -/

/-- A one-path cover of one part and a two-path cover of the other make a
three-path cover. -/
theorem glue13 {B lo hi : Box} {a b c d e f : Cell} {P Q R : List Cell}
    (hlo : Cover lo [(a, b)] [P]) (hhi : Cover hi [(c, d), (e, f)] [Q, R])
    (hpart : ∀ p, B.mem p ↔ lo.mem p ∨ hi.mem p) (hdisj : ∀ p, lo.mem p → ¬ hi.mem p) :
    Cover B [(a, b), (c, d), (e, f)] [P, Q, R] := by
  have hQ : IsPathFT Q c d := (List.forall₂_cons.1 hhi.1).1
  have hR : IsPathFT R e f := (List.forall₂_cons.1 (List.forall₂_cons.1 hhi.1).2).1
  refine Cover.glue hlo hhi hpart hdisj ?_
    (List.Forall₂.cons hlo.path (List.Forall₂.cons hQ (List.Forall₂.cons hR List.Forall₂.nil)))
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
  exact List.Perm.refl _

/-- A three-path cover and a one-path cover joining the end of the first
path to the start of the second. -/
theorem glueMid {B S R : Box} {a p1 p2 b c d q1 q2 : Cell} {P1 P2 P3 Q : List Cell}
    (hs : Cover S [(a, p1), (p2, b), (c, d)] [P1, P2, P3]) (hr : Cover R [(q1, q2)] [Q])
    (hpart : ∀ p, B.mem p ↔ S.mem p ∨ R.mem p) (hdisj : ∀ p, S.mem p → ¬ R.mem p)
    (h1 : Adj p1 q1) (h2 : Adj q2 p2) : Cover B [(a, b), (c, d)] [P1 ++ Q ++ P2, P3] := by
  have hP1 : IsPathFT P1 a p1 := (List.forall₂_cons.1 hs.1).1
  have hP2 : IsPathFT P2 p2 b := (List.forall₂_cons.1 (List.forall₂_cons.1 hs.1).2).1
  have hP3 : IsPathFT P3 c d :=
    (List.forall₂_cons.1 (List.forall₂_cons.1 (List.forall₂_cons.1 hs.1).2).2).1
  refine Cover.glue hs hr hpart hdisj ?_
    (List.Forall₂.cons ((hP1.append hr.path h1).append hP2 h2)
      (List.Forall₂.cons hP3 List.Forall₂.nil))
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
  exact List.Perm.append_left P1
    (List.perm_append_comm.trans (List.Perm.of_eq (List.append_assoc _ _ _)))

/-- `ffr` and `fto` agree on the canonical box without a swap. -/
theorem ffr_boxO (U V : ℕ) (k : Bool × Bool) : ffr (boxO U V) k false = fto (boxO U V) k false := by
  funext p
  obtain ⟨k1, k2⟩ := k
  cases k1 <;> cases k2 <;> simp [ffr, fto, boxO]

/-- A cover of the mirrored job gives a cover of the job. -/
theorem mirror_back {U V : ℕ} {k : Bool × Bool} {a b : Cell} {P : List Cell}
    (ha : (boxO U V).mem a) (hb : (boxO U V).mem b)
    (h : Cover (boxO U V) [(ffr (boxO U V) k false a, ffr (boxO U V) k false b)] [P]) :
    Cover (boxO U V) [(a, b)] [P.map (ffr (boxO U V) k false)] := by
  rw [ffr_boxO]
  refine frame_back ha hb ?_
  simpa only [fU, fV, boxO, Bool.false_eq_true, ↓reduceIte] using h

theorem box_eq {U V W ws : ℕ} (h : W + ws = U) : (⟨0, 0, W + ws, V⟩ : Box) = boxO U V := by
  simp [boxO, h]


/-! ## Long one-interior jobs -/

theorem lsCan_sound {lc ls : Box → Cell → Cell → Option (List Cell)} (hlc : GoodS lc) (hls : GoodS ls)
    {n U V : ℕ} {p x : Cell} {P : List Cell} (h : lsCan lc ls n U V p x = some P) :
    Cover (boxO U V) [(p, x)] [P] := by
  unfold lsCan at h
  dsimp only at h
  by_cases hg : (boxO U V).mem p ∧ (boxO U V).mem x
  swap
  · simp only [hg, not_false_eq_true, ↓reduceIte, reduceCtorEq] at h
  simp only [hg, and_self, not_true_eq_false, ↓reduceIte] at h
  obtain ⟨hp, hx⟩ := hg
  simp only [Option.orElse_eq_some] at h
  rcases h with h | ⟨-, h | ⟨-, h | ⟨-, h | ⟨-, h⟩⟩⟩⟩
  · -- x next to a corner
    split_ifs at h
    exact hlc _ _ _ _ h
  · -- top part
    obtain ⟨ht, -, h⟩ := List.exists_of_findSome?_eq_some h
    split_ifs at h with hc
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨P1, h1, P2, h2, rfl⟩ := h
    generalize hj : pickC (U - 1, V - ht - 1) (U - 2, V - ht - 1) (needC ⟨0, 0, U, V - ht⟩ p) = j at h1 h2
    have hj2 : j.2 = V - ht - 1 := by rw [← hj]; exact pickC_snd _ _ _ _
    have c1 := hlc _ _ _ _ h1
    have c2 := onePath_sound h2
    have m1 := c1.start_mem.2
    have m2 := c2.start_mem.1
    simp only [Box.mem] at m1 m2
    exact glue2 c1 c2 (fun q => by simp only [boxO, Box.mem]; omega)
      (fun q => by simp only [Box.mem]; omega) (by unfold Adj; omega)
  · -- ring with p in the two-path box
    obtain ⟨ws, -, h⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨dh, -, h⟩ := List.exists_of_findSome?_eq_some h
    split_ifs at h with hc
    have c := ringO_sound h
    rw [show U - ws + ws = U by omega, Nat.sub_zero] at c
    exact c
  · -- ring with a corner job below the two-path box
    obtain ⟨Q, hQ, rfl⟩ := Option.map_eq_some_iff.1 h
    have key : ∀ p' x' : Cell, (boxO U V).mem p' → (boxO U V).mem x' →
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
          else none) = some Q → Cover (boxO U V) [(p', x')] [Q] := by
      rintro p' x' - - hq
      obtain ⟨ws, -, hq⟩ := List.exists_of_findSome?_eq_some hq
      obtain ⟨dh, -, hq⟩ := List.exists_of_findSome?_eq_some hq
      obtain ⟨da, -, hq⟩ := List.exists_of_findSome?_eq_some hq
      generalize clampN (x'.2 - (U - ws + dh) / 2) (max 8 ((U + 2) / 3)) (V - 4 - (U - ws + dh)) + da = a
        at hq
      split_ifs at hq with hc
      obtain ⟨ex, -, hq⟩ := List.exists_of_findSome?_eq_some hq
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hq
      obtain ⟨P0, h0, P1, h1, rfl⟩ := hq
      have c0 := hlc _ _ _ _ h0
      have c1 := ringO_sound h1
      have g1 := ringO_guard h1
      have m0 := c0.start_mem.2
      have m1 := c1.start_mem.1
      simp only [Box.mem] at m0 m1
      exact glue2 c0 c1 (fun q => by simp only [boxO, Box.mem]; omega)
        (fun q => by simp only [Box.mem]; omega) (by unfold Adj; omega)
    by_cases hm : U / 2 ≤ x.1
    · simp only [hm, decide_true, ↓reduceIte] at hQ ⊢
      exact mirror_back hp hx (key _ _ (ffr_mem hp) (ffr_mem hx) hQ)
    · simp only [hm, decide_false, Bool.false_eq_true, ↓reduceIte] at hQ ⊢
      exact key _ _ hp hx hQ
  · -- column split
    obtain ⟨c, -, h⟩ := List.exists_of_findSome?_eq_some h
    split_ifs at h with hc
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨P1, h1, P2, h2, rfl⟩ := h
    generalize hj : pickC (c - 1, V - 1) (c - 1, V - 2) (needC ⟨0, 0, c, V⟩ p) = j at h1 h2
    have hj1 : j.1 = c - 1 := by rw [← hj]; exact pickC_fst _ _ _ _
    have c1 := hlc _ _ _ _ h1
    have c2 := hls _ _ _ _ h2
    have m1 := c1.start_mem.2
    have m2 := c2.start_mem.1
    simp only [Box.mem] at m1 m2
    obtain ⟨hpt, hd⟩ := cut_x (V := V) (show c ≤ U by omega)
    exact glue2 c1 c2 hpt hd (by unfold Adj; omega)

theorem lsGo1_sound : ∀ n, GoodS (lsGo1 n) := by
  intro n B p x P h
  cases n with
  | zero => simp [lsGo1] at h
  | succ n =>
    simp only [lsGo1] at h
    split_ifs at h with h1 h2
    · exact onePath_sound h
    · split at h
      · simp at h
      · next k hk =>
        obtain ⟨Q, hQ, rfl⟩ := Option.map_eq_some_iff.1 h
        exact frame_back (nearK_spec hk).1 h2
          (lsCan_sound (lcGo_sound (n + 1)) (fun _ _ _ _ h0 => by simp at h0) hQ)

theorem lsGo_sound : ∀ n, GoodS (lsGo n) := by
  intro n B p x P h
  cases n with
  | zero => simp [lsGo] at h
  | succ n =>
    simp only [lsGo] at h
    split_ifs at h with h1 h2
    · exact onePath_sound h
    · split at h
      · simp at h
      · next k hk =>
        obtain ⟨Q, hQ, rfl⟩ := Option.map_eq_some_iff.1 h
        exact frame_back (nearK_spec hk).1 h2 (lsCan_sound (lcGo_sound (n + 1)) (lsGo1_sound n) hQ)

/-! ## Both ends interior -/

theorem ltSplit_sound {n U V : ℕ} {s t : Cell} {P : List Cell} (h : ltSplit n U V s t = some P) :
    Cover (boxO U V) [(s, t)] [P] := by
  unfold ltSplit at h
  dsimp only at h
  obtain ⟨Q, hQ, rfl⟩ := Option.map_eq_some_iff.1 h
  generalize hlo : (if s.2 ≤ t.2 then s else t) = lo at hQ
  generalize hhi : (if s.2 ≤ t.2 then t else s) = hi at hQ
  have key : Cover (boxO U V) [(lo, hi)] [Q] := by
    obtain ⟨m, -, hQ⟩ := List.exists_of_findSome?_eq_some hQ
    split_ifs at hQ with hc
    obtain ⟨jx, -, hQ⟩ := List.exists_of_findSome?_eq_some hQ
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hQ
    obtain ⟨P1, h1, P2, h2, rfl⟩ := hQ
    generalize hj : pickC (jx, m - 1) (jx + 1, m - 1) (needC ⟨0, 0, U, m⟩ lo) = j at h1 h2
    have hj2 : j.2 = m - 1 := by rw [← hj]; exact pickC_snd _ _ _ _
    have c1 := (lsGo_sound n _ _ _ _ h1).reverse
    have c2 := lsGo_sound n _ _ _ _ h2
    have m1 := c1.start_mem.2
    have m2 := c2.start_mem.1
    simp only [Box.mem] at m1 m2
    obtain ⟨hp, hd⟩ := cut_y (U := U) (show m ≤ V by omega)
    exact glue2 c1 c2 hp hd (by unfold Adj; omega)
  by_cases hst : s.2 ≤ t.2
  · simp only [hst, ↓reduceIte] at hlo hhi ⊢
    subst hlo hhi
    exact key
  · simp only [hst, ↓reduceIte] at hlo hhi ⊢
    subst hlo hhi
    exact key.reverse

theorem bandCan_sound {n U V : ℕ} {s t : Cell} {P : List Cell} (h : bandCan n U V s t = some P) :
    Cover (boxO U V) [(s, t)] [P] := by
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
    obtain ⟨u, hu, h⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨v, hv, h⟩ := List.exists_of_findSome?_eq_some h
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨P1, h1, P2, h2, P3, h3, rfl⟩ := h
    have c1' := (onePath_sound h1).reverse
    have c2' := lcGo_sound n _ _ _ _ h2
    have c3' := onePath_sound h3
    have m1 := c1'.start_mem
    have m2 := c2'.start_mem
    have m3 := c3'.start_mem
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hu hv
    simp only [Box.mem] at m1 m2 m3
    have cb := glueTwo (B := ⟨0, 0, U, H⟩) c1' c3' (fun q => by simp only [Box.mem]; omega)
      (fun q => by simp only [Box.mem]; omega)
    exact glue3 cb c2' (fun q => by simp only [boxO, Box.mem]; omega)
      (fun q => by simp only [Box.mem]; omega) (by unfold Adj; omega) (by unfold Adj; omega)
  · generalize max 4 ((H + 2) / 3) = cw at h
    obtain ⟨d1, -, h⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨d2, -, h⟩ := List.exists_of_findSome?_eq_some h
    generalize max (max (s.1 + 1) cw) (min (U / 3) (t.1 - cw)) + d1 = c1 at h
    generalize min (min t.1 (U - cw)) (max (U - U / 3) (c1 + cw)) - d2 = c2 at h
    split_ifs at h with hb2
    obtain ⟨u, hu, h⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨v, hv, h⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨z, hz, h⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨y, hy, h⟩ := List.exists_of_findSome?_eq_some h
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨P1, h1, P2, h2, P3, h3, P4, h4, P5, h5, rfl⟩ := h
    have c1' := (onePath_sound h1).reverse
    have c2' := lsGo_sound n _ _ _ _ h2
    have c3' := cGo_sound h3
    have c4' := (lsGo_sound n _ _ _ _ h4).reverse
    have c5' := onePath_sound h5
    have m1 := c1'.start_mem
    have m2 := c2'.start_mem
    have m3 := c3'.start_mem
    have m4 := c4'.start_mem
    have m5 := c5'.start_mem
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hu hv hz hy
    simp only [Box.mem] at m1 m2 m3 m4 m5
    have cMR := glueTwo (B := ⟨c1, a, U - c1, H⟩) c3' c5' (fun q => by simp only [Box.mem]; omega)
      (fun q => by simp only [Box.mem]; omega)
    have cBand := glue13 (B := ⟨0, a, U, H⟩) c1' cMR (fun q => by simp only [Box.mem]; omega)
      (fun q => by simp only [Box.mem]; omega)
    have cUp := glueMid (B := ⟨0, a, U, V - a⟩) cBand c2' (fun q => by simp only [Box.mem]; omega)
      (fun q => by simp only [Box.mem]; omega) (by unfold Adj; omega) (by unfold Adj; omega)
    have cAll := glue3 (B := boxO U V) cUp c4' (fun q => by simp only [boxO, Box.mem]; omega)
      (fun q => by simp only [Box.mem]; omega) (by unfold Adj; omega) (by unfold Adj; omega)
    simpa only [List.append_assoc] using cAll

theorem ringCan_sound {n U V : ℕ} {s t : Cell} {P : List Cell} (h : ringCan n U V s t = some P) :
    Cover (boxO U V) [(s, t)] [P] := by
  unfold ringCan at h
  dsimp only at h
  obtain ⟨ws, -, h⟩ := List.exists_of_findSome?_eq_some h
  split_ifs at h with hw
  simp only [Option.orElse_eq_some] at h
  rcases h with h | ⟨-, h⟩
  · obtain ⟨dh, -, h⟩ := List.exists_of_findSome?_eq_some h
    split_ifs at h with hc
    have c := ringO_sound h
    have g := ringO_guard h
    rw [show U - ws + ws = U by omega, Nat.sub_zero] at c
    exact c
  · obtain ⟨dh, -, h⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨da, -, h⟩ := List.exists_of_findSome?_eq_some h
    split_ifs at h
    all_goals
      have c := ringP_sound h
      have g := ringP_guard h
      rw [show U - ws + ws = U by omega] at c
      exact c

theorem bandPart_sound {n U V : ℕ} {f1 f2 : Cell} {Q : List Cell}
    (h : (if f1.1 < f2.1 then bandCan n U V f1 f2
      else if f2.1 < f1.1 then (bandCan n U V f2 f1).map List.reverse else none) = some Q) :
    Cover (boxO U V) [(f1, f2)] [Q] := by
  split_ifs at h with ha hb
  · exact bandCan_sound h
  · obtain ⟨R, hR, rfl⟩ := Option.map_eq_some_iff.1 h
    exact (bandCan_sound hR).reverse

theorem ringPart_sound {n U V : ℕ} {f1 f2 : Cell} {Q : List Cell}
    (h1 : (boxO U V).mem f1) (h2 : (boxO U V).mem f2)
    (h : ([false, true].findSome? fun sd =>
         if sd then (ringCan n U V (ffr (boxO U V) (true, false) false f1)
            (ffr (boxO U V) (true, false) false f2)).map (List.map (ffr (boxO U V) (true, false) false))
         else ringCan n U V f1 f2) = some Q) :
    Cover (boxO U V) [(f1, f2)] [Q] := by
  obtain ⟨sd, -, h⟩ := List.exists_of_findSome?_eq_some h
  split_ifs at h with hsd
  · obtain ⟨R, hR, rfl⟩ := Option.map_eq_some_iff.1 h
    exact mirror_back h1 h2 (ringCan_sound hR)
  · exact ringCan_sound h

theorem ltCan_sound {n U V : ℕ} {s t : Cell} {P : List Cell} (h : ltCan n U V s t = some P) :
    Cover (boxO U V) [(s, t)] [P] := by
  unfold ltCan at h
  dsimp only at h
  by_cases hg : (boxO U V).mem s ∧ (boxO U V).mem t
  swap
  · simp only [hg, not_false_eq_true, ↓reduceIte, reduceCtorEq] at h
  simp only [hg, and_self, not_true_eq_false, ↓reduceIte] at h
  obtain ⟨hs, ht⟩ := hg
  simp only [Option.orElse_eq_some] at h
  rcases h with h | ⟨-, h⟩
  · exact ltSplit_sound h
  · obtain ⟨fl, -, h⟩ := List.exists_of_findSome?_eq_some h
    simp only [Option.orElse_eq_some] at h
    cases fl
    · simp only [Bool.false_eq_true, ↓reduceIte, Option.map_id'] at h
      rcases h with h | ⟨-, h⟩
      · exact bandPart_sound h
      · exact ringPart_sound hs ht h
    · simp only [↓reduceIte] at h
      rcases h with h | ⟨-, h⟩
      · obtain ⟨Q, hQ, rfl⟩ := Option.map_eq_some_iff.1 h
        exact mirror_back hs ht (bandPart_sound hQ)
      · obtain ⟨Q, hQ, rfl⟩ := Option.map_eq_some_iff.1 h
        exact mirror_back hs ht (ringPart_sound (ffr_mem hs) (ffr_mem ht) hQ)

theorem ltGo_sound {B : Box} {s t : Cell} {P : List Cell} (h : ltGo B s t = some P) :
    Cover B [(s, t)] [P] := by
  unfold ltGo at h
  dsimp only at h
  by_cases hg : B.mem s ∧ B.mem t
  swap
  · simp only [hg, not_false_eq_true, ↓reduceIte, reduceCtorEq] at h
  simp only [hg, and_self, not_true_eq_false, ↓reduceIte] at h
  obtain ⟨Q, hQ, rfl⟩ := Option.map_eq_some_iff.1 h
  exact frame_back hg.1 hg.2 (ltCan_sound hQ)

/-- **Soundness of the long layer**: every path `longPath` returns is a
Hamiltonian path of the box from `s` to `t`. -/
theorem longPath_sound {B : Box} {s t : Cell} {P : List Cell} (h : longPath B s t = some P) :
    Cover B [(s, t)] [P] := by
  unfold longPath at h
  split_ifs at h with h1 h2
  · exact lsGo_sound _ _ _ _ _ h
  · obtain ⟨Q, hQ, rfl⟩ := Option.map_eq_some_iff.1 h
    exact (lsGo_sound _ _ _ _ _ hQ).reverse
  · exact ltGo_sound h

end StGilbert.Long
