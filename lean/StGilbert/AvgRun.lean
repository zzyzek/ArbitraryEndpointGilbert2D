/-
SPDX-License-Identifier: CC0-1.0
Dedicated to the public domain under CC0 1.0 Universal.
-/
import StGilbert.FullMain

/-!
# Turn density and average straight-run bounds

Because direction changes `turnsL (dirs P)` are super-additive across path
concatenation (`turnsL_dirs_append'`) and invariant under reversal and grid
isometries (`turnsL_dirs_reverse`, `turnsL_dirs_map`), the kernel-checked leaf
turn-density lower bounds lift directly across every layer of `stgFull`:

* `stPath_turns`: every corner-to-corner path has at least 40% turns
  (`2 * |P| ≤ 5 * turns`), hence average straight run `< 3.5` cells (`< 2.5` moves).
* `onePath_turns`: every one-interior path has at least 30% turns
  (`3 * |P| ≤ 10 * turns`), hence average straight run `< 4.33` cells.
* `tCan_turns`, `stgRules_turns`, `stgPath_turns`, `longPath_turns`,
  `stgAll_turns`: every path built by the rules (`stgRules`, `longPath`,
  `stgAll` on every box with both sides at least 20) has at least 25% turns
  (`|P| ≤ 4 * turns`), hence average straight run `< 5.0` cells (`< 4.0` moves).
* `excTile_turns`: every narrow-box tiled crinkly excursion `excTile U H` has
  at least 1/6 turns (`|P| ≤ 6 * turns`), hence average straight run `< 7.0` cells.
-/

namespace StGilbert

open Two Long Narrow

/-! ## Turn density predicate and average straight-run bound -/

/-- Turn density bound: `a * |P| ≤ b * turnsL (dirs P)` (turn fraction at least `a / b`). -/
def TurnDens (a b : ℕ) (P : List Cell) : Prop :=
  a * P.length ≤ b * turnsL (dirs P)

/-- Combined turn density bound for a two-path `ZRes` cover. -/
def TurnDens2 (a b : ℕ) (z : ZRes) : Prop :=
  a * (z.1.length + z.2.1.length) ≤ b * (turnsL (dirs z.1) + turnsL (dirs z.2.1))

/-- Number of maximal straight runs of moves in `P` (`turnsL (dirs P) + 1`). -/
def numRuns (P : List Cell) : ℕ := turnsL (dirs P) + 1

/-- Unconditional super-additivity of `turnsL (dirs _)` across list append. -/
theorem turnsL_dirs_append' (P Q : List Cell) :
    turnsL (dirs P) + turnsL (dirs Q) ≤ turnsL (dirs (P ++ Q)) := by
  by_cases hP : P = []
  · subst hP; simp [dirs, turnsL]
  by_cases hQ : Q = []
  · subst hQ; simp [dirs, turnsL]
  obtain ⟨u, hu⟩ := getLast?_some hP
  obtain ⟨v, hv⟩ := head?_some hQ
  exact turnsL_dirs_append hu hv

/-- From turn density `a / b` to strict upper bound on average straight-run
length in moves: `(|P| - 1) / numRuns P < b / a` (so average run length in
cells is strictly less than `b / a + 1`). -/
theorem avgRun_of_turnDens {a b : ℕ} {P : List Cell} (hb : 0 < b) (h : TurnDens a b P) :
    a * (P.length - 1) < b * numRuns P := by
  unfold TurnDens at h
  unfold numRuns
  have h1 : a * (P.length - 1) ≤ a * P.length := Nat.mul_le_mul_left a (Nat.sub_le _ _)
  calc a * (P.length - 1) ≤ b * turnsL (dirs P) := h1.trans h
    _ < b * turnsL (dirs P) + b := Nat.lt_add_of_pos_right hb
    _ = b * (turnsL (dirs P) + 1) := by ring

theorem TurnDens.mono {a b a' b' : ℕ} {P : List Cell} (ha : 0 < a)
    (hfrac : a' * b ≤ a * b') (h : TurnDens a b P) : TurnDens a' b' P := by
  unfold TurnDens at h ⊢
  have h1 : a * (a' * P.length) ≤ a * (b' * turnsL (dirs P)) :=
    calc a * (a' * P.length) = a' * (a * P.length) := by ring
      _ ≤ a' * (b * turnsL (dirs P)) := Nat.mul_le_mul_left _ h
      _ = (a' * b) * turnsL (dirs P) := by ring
      _ ≤ (a * b') * turnsL (dirs P) := Nat.mul_le_mul_right _ hfrac
      _ = a * (b' * turnsL (dirs P)) := by ring
  exact Nat.le_of_mul_le_mul_left h1 ha

theorem TurnDens.append {a b : ℕ} {P Q : List Cell} (hP : TurnDens a b P) (hQ : TurnDens a b Q) :
    TurnDens a b (P ++ Q) := by
  unfold TurnDens at hP hQ ⊢
  have hadd := turnsL_dirs_append' P Q
  rw [List.length_append]
  calc a * (P.length + Q.length) = a * P.length + a * Q.length := by ring
    _ ≤ b * turnsL (dirs P) + b * turnsL (dirs Q) := Nat.add_le_add hP hQ
    _ = b * (turnsL (dirs P) + turnsL (dirs Q)) := by ring
    _ ≤ b * turnsL (dirs (P ++ Q)) := Nat.mul_le_mul_left _ hadd

theorem TurnDens.append3 {a b : ℕ} {P Q R : List Cell} (hP : TurnDens a b P)
    (hQ : TurnDens a b Q) (hR : TurnDens a b R) : TurnDens a b (P ++ Q ++ R) :=
  (hP.append hQ).append hR

theorem TurnDens.reverse {a b : ℕ} {P : List Cell} (h : TurnDens a b P) : TurnDens a b P.reverse := by
  unfold TurnDens at h ⊢
  rw [List.length_reverse, turnsL_dirs_reverse]
  exact h

theorem TurnDens.map {a b : ℕ} {P : List Cell} {f : Cell → Cell} {g : ℤ × ℤ → ℤ × ℤ}
    (h : TurnDens a b P) (hfg : ∀ x ∈ P, ∀ y ∈ P, dvec (f x) (f y) = g (dvec x y))
    (hg : Function.Injective g) : TurnDens a b (P.map f) := by
  unfold TurnDens at h ⊢
  rw [List.length_map, turnsL_dirs_map hfg hg]
  exact h

theorem TurnDens.translate {a b : ℕ} {P : List Cell} (h : TurnDens a b P) (d : Cell) :
    TurnDens a b (P.map (tr d)) :=
  h.map (fun _ _ _ _ => by unfold dvec tr; ext <;> simp) Function.injective_id

theorem TurnDens.transpose {a b : ℕ} {P : List Cell} (h : TurnDens a b P) :
    TurnDens a b (P.map Prod.swap) :=
  h.map (fun _ _ _ _ => by unfold dvec; ext <;> simp) Prod.swap_injective

theorem TurnDens.mirror {a b : ℕ} {B : Box} {P : List Cell} (h : TurnDens a b P)
    (hB : ∀ p ∈ P, B.mem p) : TurnDens a b (P.map B.refl) :=
  h.map (g := fun d => (-d.1, d.2)) (fun x hx y hy => by
      have mx := hB x hx; have my := hB y hy
      unfold Box.mem at mx my; unfold dvec Box.refl; ext <;> (simp only; try omega))
    (fun p q e => by
      simp only [Prod.mk.injEq, neg_inj] at e
      exact Prod.ext e.1 e.2)

theorem TurnDens.mirrorY {a b : ℕ} {B : Box} {P : List Cell} (h : TurnDens a b P)
    (hB : ∀ p ∈ P, B.mem p) : TurnDens a b (P.map B.reflY) :=
  h.map (g := fun d => (d.1, -d.2)) (fun x hx y hy => by
      have mx := hB x hx; have my := hB y hy
      unfold Box.mem at mx my; unfold dvec Box.reflY; ext <;> (simp only; try omega))
    (fun p q e => by
      simp only [Prod.mk.injEq, neg_inj] at e
      exact Prod.ext e.1 e.2)

theorem TurnDens.fto {a b : ℕ} {B : Box} {k : Bool × Bool} {sw : Bool} {P : List Cell}
    (h : TurnDens a b P) (hP : ∀ x ∈ P, (boxO (fU B sw) (fV B sw)).mem x) :
    TurnDens a b (P.map (StGilbert.fto B k sw)) :=
  h.map (fun x hx y hy => dvec_fto (hP x hx) (hP y hy)) (fdir_inj k sw)

theorem TurnDens.mirrorO {a b U V : ℕ} {k : Bool × Bool} {P : List Cell} (h : TurnDens a b P)
    (hP : ∀ x ∈ P, (boxO U V).mem x) : TurnDens a b (P.map (ffr (boxO U V) k false)) := by
  rw [ffr_boxO]
  exact h.fto (fun x hx => by simpa [fU, fV, boxO] using hP x hx)

theorem TurnDens2.of_parts {a b : ℕ} {P1 P2 : List Cell} {f : Bool}
    (h1 : TurnDens a b P1) (h2 : TurnDens a b P2) : TurnDens2 a b (P1, P2, f) := by
  unfold TurnDens at h1 h2
  unfold TurnDens2
  dsimp only
  linarith

theorem TurnDens2.join {a b : ℕ} {z : ZRes} {M : List Cell} (hz : TurnDens2 a b z)
    (hM : TurnDens a b M) : TurnDens a b (z.1 ++ M ++ z.2.1) := by
  unfold TurnDens2 at hz
  unfold TurnDens at hM ⊢
  have h1 := turnsL_dirs_append' (z.1 ++ M) z.2.1
  have h2 := turnsL_dirs_append' z.1 M
  simp only [List.length_append]
  have h3 : turnsL (dirs z.1) + turnsL (dirs M) + turnsL (dirs z.2.1) ≤
      turnsL (dirs (z.1 ++ M ++ z.2.1)) := by omega
  calc a * (z.1.length + M.length + z.2.1.length)
      = a * (z.1.length + z.2.1.length) + a * M.length := by ring
    _ ≤ b * (turnsL (dirs z.1) + turnsL (dirs z.2.1)) + b * turnsL (dirs M) := Nat.add_le_add hz hM
    _ = b * (turnsL (dirs z.1) + turnsL (dirs M) + turnsL (dirs z.2.1)) := by ring
    _ ≤ b * turnsL (dirs (z.1 ++ M ++ z.2.1)) := Nat.mul_le_mul_left _ h3

theorem TurnDens2.ext_left {a b : ℕ} {z : ZRes} {Q : List Cell} {f : Bool}
    (hz : TurnDens2 a b z) (hQ : TurnDens a b Q) : TurnDens2 a b (z.1 ++ Q, z.2.1, f) := by
  unfold TurnDens2 at hz ⊢
  unfold TurnDens at hQ
  dsimp only
  have h1 := turnsL_dirs_append' z.1 Q
  rw [List.length_append]
  calc a * (z.1.length + Q.length + z.2.1.length)
      = a * (z.1.length + z.2.1.length) + a * Q.length := by ring
    _ ≤ b * (turnsL (dirs z.1) + turnsL (dirs z.2.1)) + b * turnsL (dirs Q) := Nat.add_le_add hz hQ
    _ = b * (turnsL (dirs z.1) + turnsL (dirs Q) + turnsL (dirs z.2.1)) := by ring
    _ ≤ b * (turnsL (dirs (z.1 ++ Q)) + turnsL (dirs z.2.1)) :=
      Nat.mul_le_mul_left _ (by omega)

theorem TurnDens2.ext_right {a b : ℕ} {z : ZRes} {Q : List Cell} {f : Bool}
    (hz : TurnDens2 a b z) (hQ : TurnDens a b Q) : TurnDens2 a b (z.1, Q ++ z.2.1, f) := by
  unfold TurnDens2 at hz ⊢
  unfold TurnDens at hQ
  dsimp only
  have h1 := turnsL_dirs_append' Q z.2.1
  rw [List.length_append]
  calc a * (z.1.length + (Q.length + z.2.1.length))
      = a * (z.1.length + z.2.1.length) + a * Q.length := by ring
    _ ≤ b * (turnsL (dirs z.1) + turnsL (dirs z.2.1)) + b * turnsL (dirs Q) := Nat.add_le_add hz hQ
    _ = b * (turnsL (dirs z.1) + (turnsL (dirs Q) + turnsL (dirs z.2.1))) := by ring
    _ ≤ b * (turnsL (dirs z.1) + turnsL (dirs (Q ++ z.2.1))) :=
      Nat.mul_le_mul_left _ (by omega)

theorem TurnDens2.ext_both {a b : ℕ} {z : ZRes} {Q1 Q2 : List Cell} {f : Bool}
    (hz : TurnDens2 a b z) (h1 : TurnDens a b Q1) (h2 : TurnDens a b Q2) :
    TurnDens2 a b (z.1 ++ Q1, Q2 ++ z.2.1, f) :=
  (hz.ext_left (f := f) h1).ext_right (f := f) h2

theorem TurnDens2.fto_pair {a b : ℕ} {B : Box} {k : Bool × Bool} {sw : Bool} {z : ZRes} {f : Bool}
    (hz : TurnDens2 a b z)
    (m1 : ∀ x ∈ z.1, (boxO (fU B sw) (fV B sw)).mem x)
    (m2 : ∀ x ∈ z.2.1, (boxO (fU B sw) (fV B sw)).mem x) :
    TurnDens2 a b (z.1.map (StGilbert.fto B k sw), z.2.1.map (StGilbert.fto B k sw), f) := by
  unfold TurnDens2 at hz ⊢
  dsimp only
  rw [List.length_map, List.length_map,
    turnsL_dirs_map (fun x hx y hy => dvec_fto (m1 x hx) (m1 y hy)) (fdir_inj k sw),
    turnsL_dirs_map (fun x hx y hy => dvec_fto (m2 x hx) (m2 y hy)) (fdir_inj k sw)]
  exact hz

theorem TurnDens2.wBack_fto {a b : ℕ} {B : Box} {k : Bool × Bool} {sw : Bool} {z : ZRes}
    (hz : TurnDens2 a b z)
    (m1 : ∀ x ∈ z.1, (boxO (fU B sw) (fV B sw)).mem x)
    (m2 : ∀ x ∈ z.2.1, (boxO (fU B sw) (fV B sw)).mem x) :
    TurnDens2 a b (Two.wBack (StGilbert.fto B k sw) z) :=
  hz.fto_pair m1 m2

theorem TurnDens2.translate {a b : ℕ} {z : ZRes} {d : Cell} (hz : TurnDens2 a b z) :
    TurnDens2 a b (z.1.map (tr d), z.2.1.map (tr d), z.2.2) := by
  unfold TurnDens2 at hz ⊢
  dsimp only
  have hfg : ∀ P : List Cell, ∀ x ∈ P, ∀ y ∈ P, dvec (tr d x) (tr d y) = id (dvec x y) :=
    fun _ _ _ _ _ => by unfold dvec tr; ext <;> simp
  rw [List.length_map, List.length_map,
    turnsL_dirs_map (hfg z.1) Function.injective_id,
    turnsL_dirs_map (hfg z.2.1) Function.injective_id]
  exact hz

/-! ## Corner construction: `stPath` (`≥ 40%` turns, avg run `< 3.5` cells) -/

def RecTurn (go : Box → Cell → Cell → List Cell) (B : Box) : Prop :=
  ∀ B' a' b', Inv1 B' a' b' → B'.w + B'.h < B.w + B.h → TurnDens 2 5 (go B' a' b')

theorem c2b_leaf_turns {x0 y0 w h cs : ℕ} {a b : Cell}
    (hs : ShapeOK ⟨x0, y0, w, h⟩) (h12 : 12 ≤ w)
    (hcs : cs % 2 = 0 ∧ cs ≤ w / 2 ∧ cs ≤ 3 * (h / 2) ∧
      (w / 2 ≤ cs + 1 ∨ 3 * (h / 2) ≤ cs + 1))
    (hl : cs ≤ 11 ∧ h ≤ 11) (hab : Compat ⟨x0, y0, w, h⟩ a b)
    (ha : NearC ⟨x0, y0, w, h⟩ (false, false) a) (hb : NearC ⟨x0, y0, w, h⟩ (false, true) b) :
    ∀ P ∈ (stripPaths0 cs h (toO ⟨x0, y0, w, h⟩ a) (toO ⟨x0, y0, w, h⟩ b)).map
        (List.map (tr (x0, y0))), TurnDens 2 5 P := by
  obtain ⟨s1, s2, s3, s4⟩ := hs
  obtain ⟨c1, c2, c3, c4⟩ := hcs
  obtain ⟨⟨ha1, ha2, ha3, ha4⟩, had⟩ := ha
  obtain ⟨⟨hb1, hb2, hb3, hb4⟩, hbd⟩ := hb
  obtain ⟨hp1, hp2⟩ := hab
  dsimp only at *
  simp only [Bool.cond_false, Bool.cond_true] at had hbd
  have hcs6 : 6 ≤ cs := by omega
  have sc : StripCol h (toO ⟨x0, y0, w, h⟩ a) (toO ⟨x0, y0, w, h⟩ b) := by
    clear * - hp1 hp2 ha1 ha3 hb1 hb3
    unfold StripCol toO col; dsimp only
    simp only [col] at hp1 hp2
    by_cases hodd : w % 2 = 1 ∧ h % 2 = 1
    · have := hp1 hodd; clear hp1 hp2; right; omega
    · have := hp2 hodd; clear hp1 hp2; left; omega
  clear hp1 hp2
  have nA : NearC ⟨0, 0, cs, h⟩ (false, false) (toO ⟨x0, y0, w, h⟩ a) := by
    clear * - ha1 ha3 had hcs6 s2
    unfold toO NearC Box.mem; dsimp only; simp only [Bool.cond_false]; omega
  have nB : NearC ⟨0, 0, cs, h⟩ (false, true) (toO ⟨x0, y0, w, h⟩ b) := by
    clear * - hb1 hb3 hb4 hbd hcs6 s2
    unfold toO NearC Box.mem; dsimp only; simp only [Bool.cond_false, Bool.cond_true]; omega
  intro P hP
  obtain ⟨Q, hQ, rfl⟩ := List.mem_map.1 hP
  exact TurnDens.translate (a := 2) (b := 5) (leaf2_turns c1 (by omega) (by omega) s2 hl.2 nA nB sc Q hQ) _

theorem case1_turns {go : Box → Cell → Cell → List Cell} {B : Box} {a b : Cell} {ay by' : Bool}
    (hturn : RecTurn go B) (hs : ShapeOK B) (hhw : B.h ≤ B.w) (h12 : 12 ≤ B.w)
    (hc : Compat B a b) (ha : NearC B (false, ay) a) (hb : NearC B (true, by') b) :
    TurnDens 2 5 (case1 go B a b) := by
  obtain ⟨x0, y0, w, h⟩ := B
  dsimp only at hhw h12
  unfold case1 j1v j1u
  dsimp only
  have hcs := (cut1_spec w h).1
  exact (hturn _ _ _ (c1_lo hs hhw h12 (cut1_spec w h) (flipK_spec _ a) ha)
      (by dsimp only [Box.lox]; omega)).append
    (hturn _ _ _ (c1_hi hs hhw h12 (cut1_spec w h) (flipK_spec _ a) hc hb)
      (by dsimp only [Box.hix]; omega))

theorem case2a_turns {go : Box → Cell → Cell → List Cell} {B : Box} {a b : Cell}
    (hturn : RecTurn go B) (hs : ShapeOK B) (hhw : B.h ≤ B.w) (h12 : 12 ≤ B.w)
    (hok : Ok2a B.w B.h) (hc : Compat B a b) (ha : NearC B (false, false) a)
    (hb : NearC B (false, true) b) : TurnDens 2 5 (case2a go B a b) := by
  obtain ⟨x0, y0, w, h⟩ := B
  dsimp only at hhw h12 hok
  have hok' := hok; unfold Ok2a at hok'
  unfold case2a j2v j2u; dsimp only
  have hr := (r2a_spec w h).1
  exact (hturn _ _ _ (c2a_lo hs hhw h12 (r2a_spec w h) hok (flipK_spec _ a) ha)
      (by dsimp only [Box.loy]; omega)).append
    (hturn _ _ _ (c2a_hi hs hhw h12 (r2a_spec w h) hok (flipK_spec _ a) hc hb)
      (by dsimp only [Box.hiy]; omega))

theorem case2b_turns {go : Box → Cell → Cell → List Cell} {B : Box} {a b : Cell}
    (hturn : RecTurn go B) (hs : ShapeOK B) (hhw : B.h ≤ B.w) (h12 : 12 ≤ B.w)
    (hc : Compat B a b) (ha : NearC B (false, false) a) (hb : NearC B (false, true) b) :
    TurnDens 2 5 (case2b go B a b) := by
  obtain ⟨x0, y0, w, h⟩ := B
  dsimp only at hhw h12
  have hcs := cs2b_spec w h
  have s2 : 4 ≤ h := hs.2.1
  have hrest := c2b_rest hs hhw h12 hcs (flipK_spec _ a) (flipK_spec _ b) hc
  have hRt := hturn _ _ _ hrest (by dsimp only [Box.hix]; omega)
  unfold case2b; dsimp only
  split_ifs with hl
  · have hLt := c2b_leaf_turns hs h12 hcs hl hc ha hb
    have e : (stripPaths0 (cs2b w h) h (toO ⟨x0, y0, w, h⟩ a) (toO ⟨x0, y0, w, h⟩ b)).map
        (List.map (tr (x0, y0))) = [sPath ⟨x0, y0, w, h⟩ a b 0, sPath ⟨x0, y0, w, h⟩ a b 1] := rfl
    rw [e] at hLt
    exact (hLt _ (by simp)).append3 hRt (hLt _ (by simp))
  · exact (hturn _ _ _ (c2b_lo hs hhw h12 hcs hl (flipK_spec _ a) ha)
        (by dsimp only [Box.lox, Box.loy]; omega)).append3 hRt
      (hturn _ _ _ (c2b_hi hs hhw h12 hcs hl (flipK_spec _ b) hb)
        (by dsimp only [Box.lox, Box.hiy]; omega))

theorem case3_turns {go : Box → Cell → Cell → List Cell} {B : Box} {a b : Cell}
    (hturn : RecTurn go B) (hw8 : 8 ≤ B.w) (hh8 : 8 ≤ B.h)
    (ha1 : 2 * B.w ≤ 3 * B.h) (ha2 : 2 * B.h ≤ 3 * B.w)
    (hc : Compat B a b) (ha : NearC B (false, false) a) (hb : NearC B (true, false) b) :
    TurnDens 2 5 (case3 go B a b) := by
  obtain ⟨x0, y0, w, h⟩ := B
  dsimp only at hw8 hh8 ha1 ha2
  have hr := r3h_spec h
  unfold case3 h3j1v h3j2v h3j1u h3j2u
  dsimp only [Box.loy, Box.hiy, Box.lox, Box.hix]
  exact (hturn _ _ _ (c3_b1 hw8 hh8 ha1 ha2 hr (flipK_spec _ a) ha) (by dsimp only; omega)).append3
    (hturn _ _ _ (c3_b2 hw8 hh8 ha1 ha2 hr (flipK_spec _ a) (flipK_spec _ b) hc) (by dsimp only; omega))
    (hturn _ _ _ (c3_b3 hw8 hh8 ha1 ha2 hr (flipK_spec _ b) hb) (by dsimp only; omega))

theorem stepB_turns {go : Box → Cell → Cell → List Cell} {B : Box} {a b : Cell} {ay by' : Bool}
    (hturn : RecTurn go B) (hs : ShapeOK B) (hhw : B.h ≤ B.w) (h12 : 12 ≤ B.w)
    (hc : Compat B a b) (ha : NearC B (false, ay) a) (hb : NearC B (true, by') b) :
    TurnDens 2 5 (stepB go B a b) := by
  have s2 := hs.2.1; have had := ha.2; have hbd := hb.2; have ham := ha.1; have hbm := hb.1
  unfold Box.mem at ham hbm; unfold stepB
  split_ifs with h3
  · cases ay <;> cases by' <;> simp only [Bool.cond_false, Bool.cond_true] at had hbd <;>
    first
    | exact case3_turns hturn (by omega) (by omega) h3.2.2 (by omega) hc ha hb
    | omega
  · exact case1_turns hturn hs hhw h12 hc ha hb

theorem stepF_turns {go : Box → Cell → Cell → List Cell} {B : Box} {a b : Cell}
    (hrec : RecOK go B) (hturn : RecTurn go B) (hinv : Inv1 B a b) (hhw : B.h ≤ B.w)
    (h12 : 12 ≤ B.w) (hf : First B a b) : TurnDens 2 5 (stepF go B a b) := by
  obtain ⟨hs, hc, ⟨kax, kay⟩, ⟨kbx, kby⟩, hne, ha, hb⟩ := hinv
  have had := ha.2; have hbd := hb.2; have ham := ha.1; have hbm := hb.1; have s2 := hs.2.1
  unfold Box.mem at ham hbm; unfold First at hf; unfold stepF
  split_ifs with hb1 h3t hok htop
  · have hturnT : RecTurn (fun B' a' b' => (go B'.T a'.swap b'.swap).map Prod.swap) B.T := by
      intro B' a' b' hi hlt
      exact (hturn B'.T a'.swap b'.swap hi.transpose (by simp only [Box.T] at hlt ⊢; omega)).transpose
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
       exact (case3_turns hturnT (by simp only [Box.T]; omega) (by simp only [Box.T]; omega)
         (by simp only [Box.T]; omega) (by simp only [Box.T]; omega) hinvT.2.1 haT hbT).transpose)
  · cases kax <;> cases kay <;> cases kbx <;> cases kby <;>
    simp only [Bool.cond_false, Bool.cond_true] at had hbd <;>
    first
    | exact absurd rfl hne
    | exact case2a_turns hturn hs hhw h12 hok hc ha hb
    | omega
  · cases kax <;> cases kay <;> cases kbx <;> cases kby <;>
    simp only [Bool.cond_false, Bool.cond_true] at had hbd <;>
    first
    | exact absurd rfl hne
    | exact case2b_turns hturn hs hhw h12 hc ha hb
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
       exact (stepB_turns hturn hs hhw h12 hinvY.2.1 haY hbY).mirrorY
         (fun p hp => (hcov.2.2 p).1 (by simpa using hp)))
  · cases kax <;> cases kbx <;> simp only [Bool.cond_false, Bool.cond_true] at had hbd <;>
    first
    | exact stepB_turns hturn hs hhw h12 hc ha hb
    | omega

theorem stepS_turns {go : Box → Cell → Cell → List Cell} {B : Box} {a b : Cell}
    (hrec : RecOK go B) (hturn : RecTurn go B) (hinv : Inv1 B a b) (hhw : B.h ≤ B.w)
    (h12 : 12 ≤ B.w) (hnr : ¬ (B.x0 + 1 < a.1 ∧ B.x0 + 1 < b.1)) :
    TurnDens 2 5 (stepS go B a b) := by
  unfold stepS
  split_ifs with hf
  · exact stepF_turns hrec hturn hinv hhw h12 hf
  · refine (stepF_turns hrec hturn hinv.symm hhw h12 ?_).reverse
    obtain ⟨hs, -, ⟨kax, kay⟩, ⟨kbx, kby⟩, hne, ⟨ham, had⟩, ⟨hbm, hbd⟩⟩ := hinv
    have s2 := hs.2.1; unfold Box.mem at ham hbm; unfold First at hf ⊢
    cases kax <;> cases kay <;> cases kbx <;> cases kby <;>
    simp only [Bool.cond_false, Bool.cond_true] at had hbd <;>
    first
    | exact absurd rfl hne
    | omega

theorem core_turns {go : Box → Cell → Cell → List Cell} {B : Box} {a b : Cell}
    (hrec : RecOK go B) (hturn : RecTurn go B) (hinv : Inv1 B a b) (hhw : B.h ≤ B.w) :
    TurnDens 2 5 (core go B a b) := by
  unfold core
  split_ifs with hw hr
  · exact TurnDens.translate (a := 2) (b := 5) (leaf1_turns hinv.toOrigin hhw hw) _
  · obtain ⟨-, -, ⟨kax, kay⟩, -, -, ⟨ham, had⟩, ⟨hbm, -⟩⟩ := id hinv
    have hnr : ¬ (B.x0 + 1 < (B.refl a).1 ∧ B.x0 + 1 < (B.refl b).1) := by
      have ham' := ham; unfold Box.mem at ham'; unfold Box.refl; dsimp only
      cases kax <;> simp only [Bool.cond_false, Bool.cond_true] at had <;> omega
    have hcov := stepS_cover hrec hinv.mirror hhw (by omega) hnr
    exact (stepS_turns hrec hturn hinv.mirror hhw (by omega) hnr).mirror
      (fun p hp => (hcov.2.2 p).1 (by simpa using hp))
  · exact stepS_turns hrec hturn hinv hhw (by omega) hr

theorem solve_turns : ∀ (n : ℕ) (B : Box) (a b : Cell), Inv1 B a b → B.w + B.h ≤ n →
    TurnDens 2 5 (solve n B a b)
  | 0, _, _, _, hinv, hn => by obtain ⟨⟨s1, -, -, -⟩, -⟩ := hinv; omega
  | n + 1, B, a, b, hinv, hn => by
    unfold solve
    split_ifs with hhw
    · exact core_turns (fun B' a' b' hi hlt => solve_cover n B' a' b' hi (by omega))
        (fun B' a' b' hi hlt => solve_turns n B' a' b' hi (by omega)) hinv hhw
    · exact (core_turns (go := solve n) (B := B.T)
        (fun B' a' b' hi hlt => solve_cover n B' a' b' hi (by simp only [Box.T] at hlt; omega))
        (fun B' a' b' hi hlt => solve_turns n B' a' b' hi (by simp only [Box.T] at hlt; omega))
        hinv.transpose (by simp only [Box.T]; omega)).transpose

/-- **Turn density of corner jobs**: `2 * |P| ≤ 5 * turnsL (dirs P)` (`≥ 40%`
turns, average straight run `< 3.5` cells). -/
theorem stPath_turns {B : Box} {a b : Cell} (h : Inv1 B a b) : TurnDens 2 5 (stPath B a b) :=
  solve_turns _ B a b h le_rfl

theorem cGo_turns {B : Box} {a b : Cell} {P : List Cell} (h : cGo B a b = some P) :
    TurnDens 2 5 P := by
  unfold cGo at h
  split_ifs at h with hi
  cases h
  exact stPath_turns hi

/-! ## One-interior construction: `onePath` (`≥ 30%` turns, avg run `< 4.33` cells) -/

def GoodST (go : Box → Cell → Cell → Option (List Cell)) : Prop :=
  ∀ B pi x P, go B pi x = some P → TurnDens 3 10 P

def GoodZT (goZ : Box → Cell → Cell → Cell → Cell → Option ZRes) : Prop :=
  ∀ Q pi x e1 e2 z, goZ Q pi x e1 e2 = some z → TurnDens2 3 10 z

section
variable {go : Box → Cell → Cell → Option (List Cell)}
  {goZ : Box → Cell → Cell → Cell → Cell → Option ZRes}

theorem sZoomBit_turns (hzt : GoodZT goZ) {U V : ℕ} {pi x : Cell} {c r a : ℕ}
    {P : List Cell} (h : sZoomBit goZ U V pi x c r a = some P) : TurnDens 3 10 P := by
  unfold sZoomBit at h
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨PR, hPR, PT, hPT, z, hzz, rfl⟩ := h
  have tR : TurnDens 3 10 PR := (cGo_turns hPR).mono (by omega) (by norm_num)
  have tT : TurnDens 3 10 PT := (cGo_turns hPT).mono (by omega) (by norm_num)
  have tz := hzt _ _ _ _ _ _ hzz
  split_ifs
  · simpa only [List.append_assoc] using tz.join (tT.reverse.append tR.reverse)
  · simpa only [List.append_assoc] using tz.join (tR.append tT)

theorem sUturnBit_turns {U V : ℕ} {pi x : Cell} {c a : ℕ} {P : List Cell} (hl : zLeaf c V)
    (h : sUturnBit U V pi x c a = some P) : TurnDens 3 10 P := by
  unfold sUturnBit at h
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨PR, hPR, z, hzz, rfl⟩ := h
  have tR : TurnDens 3 10 PR := (cGo_turns hPR).mono (by omega) (by norm_num)
  have hh : V < 32 := by unfold zLeaf at hl; omega
  have tz : TurnDens2 3 10 z := (zLeafT_run_turns hh hzz).2.2
  split_ifs
  · exact tz.join tR.reverse
  · exact tz.join tR

theorem sRun_turns (hgt : GoodST go) (hzt : GoodZT goZ) {U V : ℕ} {pi x : Cell} {s : SStep}
    {P : List Cell} (hv : sValid U V pi x s) (h : sRun go goZ U V pi x s = some P) :
    TurnDens 3 10 P := by
  cases s with
  | sep c j =>
    unfold sRun at h
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨P1, h1, Q, h2, rfl⟩ := h
    have t1 : TurnDens 3 10 P1 := (cGo_turns h1).mono (by omega) (by norm_num)
    exact t1.append (hgt _ _ _ _ h2)
  | zoom c r =>
    unfold sRun at h
    rcases orElse_some h with h | h <;> exact sZoomBit_turns hzt h
  | lsplit c r a b =>
    unfold sRun at h
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨P1, h1, P2, h2, P3, h3, rfl⟩ := h
    have t1 : TurnDens 3 10 P1 := (cGo_turns h1).mono (by omega) (by norm_num)
    have t2 : TurnDens 3 10 P2 := (cGo_turns h2).mono (by omega) (by norm_num)
    exact t1.append3 t2 (hgt _ _ _ _ h3)
  | uturn c =>
    simp only [sValid] at hv
    unfold sRun at h
    rcases orElse_some h with h | h <;> exact sUturnBit_turns hv.2.1 h

theorem sCan_turns (hgt : GoodST go) (hzt : GoodZT goZ) {U V : ℕ} {pi x : Cell} {P : List Cell}
    (h : sCan go goZ U V pi x = some P) : TurnDens 3 10 P := by
  unfold sCan at h
  split_ifs at h with hl
  · have hU9 : (boxO U V).w ≤ 9 := by unfold sLeaf at hl; simp only [boxO]; omega
    have hV9 : (boxO U V).h ≤ 9 := by unfold sLeaf at hl; simp only [boxO]; omega
    exact (leafG_run_turns hU9 hV9 h).2
  · split at h
    · rename_i s hs
      have hv := List.find?_some hs
      simp only [sValidO, decide_eq_true_eq, Bool.false_eq_true, ↓reduceIte] at hv
      exact sRun_turns hgt hzt hv h
    · rename_i s hs
      have hv := List.find?_some hs
      simp only [sValidO, decide_eq_true_eq, ↓reduceIte] at hv
      obtain ⟨Q, hQ, rfl⟩ := Option.map_eq_some_iff.1 h
      exact (sRun_turns hgt hzt hv hQ).transpose
    · cases h

theorem sStep_turns (hg : GoodS go) (hz : GoodZ goZ) (hgt : GoodST go) (hzt : GoodZT goZ)
    {B : Box} {pi x : Cell} {P : List Cell} (h : sStep go goZ B pi x = some P) :
    TurnDens 3 10 P := by
  unfold sStep at h
  by_cases hx : B.mem x
  · simp only [hx, not_true_eq_false, ↓reduceIte] at h
    by_cases hinv : Inv1 B pi x
    · simp only [hinv, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact (stPath_turns hinv).mono (by omega) (by norm_num)
    · simp only [hinv, ↓reduceIte] at h
      split at h
      · cases h
      · rename_i k hk
        obtain ⟨Q, hQ, rfl⟩ := Option.map_eq_some_iff.1 h
        obtain ⟨-, -, hm⟩ := cover1_facts (sCan_sound hg hz hQ)
        exact (sCan_turns hgt hzt hQ).fto (fun p hp => by simpa [fU, fV] using hm p hp)
  · simp only [hx, not_false_eq_true, ↓reduceIte] at h
    cases h

theorem zRun_turns (hgt : GoodST go) (hzt : GoodZT goZ) {U V : ℕ} {pi x E1 E2 : Cell} {s : ZStep}
    {z : ZRes} (h : zRun go goZ U V pi x E1 E2 s = some z) : TurnDens2 3 10 z := by
  cases s with
  | hsplit r =>
    unfold zRun at h
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨A, hA, P, hP, rfl⟩ := h
    have tA : TurnDens 3 10 A := (cGo_turns hA).mono (by omega) (by norm_num)
    exact TurnDens2.of_parts tA (hgt _ _ _ _ hP)
  | vsplit c =>
    unfold zRun at h
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨A, hA, P, hP, rfl⟩ := h
    have tA : TurnDens 3 10 A := (cGo_turns hA).mono (by omega) (by norm_num)
    exact TurnDens2.of_parts tA (hgt _ _ _ _ hP)
  | zoom c r =>
    unfold zRun at h
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨PR, hPR, PT, hPT, z', hz', rfl⟩ := h
    have tR : TurnDens 3 10 PR := (cGo_turns hPR).mono (by omega) (by norm_num)
    have tT : TurnDens 3 10 PT := (cGo_turns hPT).mono (by omega) (by norm_num)
    have tz := hzt _ _ _ _ _ _ hz'
    split_ifs
    · exact tz.ext_both tT.reverse tR.reverse
    · exact tz.ext_both tR tT
  | vpeel c =>
    unfold zRun at h
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨PR, hPR, z', hz', rfl⟩ := h
    have tR : TurnDens 3 10 PR := (cGo_turns hPR).mono (by omega) (by norm_num)
    have tz := hzt _ _ _ _ _ _ hz'
    split_ifs
    · exact tz.ext_right tR.reverse
    · exact tz.ext_left tR
  | hpeel r =>
    unfold zRun at h
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨PT, hPT, z', hz', rfl⟩ := h
    have tT : TurnDens 3 10 PT := (cGo_turns hPT).mono (by omega) (by norm_num)
    have tz := hzt _ _ _ _ _ _ hz'
    split_ifs
    · exact tz.ext_left tT.reverse
    · exact tz.ext_right tT

theorem zCan_turns (hgt : GoodST go) (hzt : GoodZT goZ) {U V : ℕ} {pi x E1 E2 : Cell} {z : ZRes}
    (h : zCan go goZ U V pi x E1 E2 = some z) : TurnDens2 3 10 z := by
  unfold zCan at h
  split_ifs at h with hl
  · have hh : V < 32 := by unfold zLeaf at hl; omega
    exact (zLeafT_run_turns hh h).2.2
  · split at h
    · exact zRun_turns hgt hzt h
    · cases h

theorem zStep_turns (hg : GoodS go) (hz : GoodZ goZ) (hgt : GoodST go) (hzt : GoodZT goZ)
    {Q : Box} {pi x e1 e2 : Cell} {z : ZRes} (h : zStep go goZ Q pi x e1 e2 = some z) :
    TurnDens2 3 10 z := by
  unfold zStep at h
  by_cases hm : Q.mem x ∧ Q.mem e1 ∧ Q.mem e2
  · simp only [hm, and_self, not_true_eq_false, ↓reduceIte] at h
    split at h
    · cases h
    · rename_i k hk
      split_ifs at h with ha hb
      · obtain ⟨z', hz', rfl⟩ := Option.map_eq_some_iff.1 h
        obtain ⟨-, -, -, -, m1, m2⟩ := zcover_facts (zCan_sound hg hz hz')
        exact (zCan_turns hgt hzt hz').fto_pair m1 m2
      · obtain ⟨z', hz', rfl⟩ := Option.map_eq_some_iff.1 h
        obtain ⟨-, -, -, -, m1, m2⟩ := zcover_facts (zCan_sound hg hz hz')
        exact (zCan_turns hgt hzt hz').fto_pair m1 m2
  · simp only [hm, not_false_eq_true, ↓reduceIte] at h
    cases h

end

theorem gen1_turns : ∀ n, GoodST (sGo n) ∧ GoodZT (zGo n)
  | 0 => ⟨fun _ _ _ _ h => by simp [sGo] at h, fun _ _ _ _ _ _ h => by simp [zGo] at h⟩
  | n + 1 => by
    obtain ⟨hs, hz⟩ := gen1_sound n
    obtain ⟨hst, hzt⟩ := gen1_turns n
    exact ⟨fun B pi x P h => sStep_turns hs hz hst hzt (by simpa only [sGo] using h),
      fun Q pi x e1 e2 z h => zStep_turns hs hz hst hzt (by simpa only [zGo] using h)⟩

/-- **Turn density of one-interior paths**: `3 * |P| ≤ 10 * turnsL (dirs P)`
(`≥ 30%` turns, average straight run `< 4.33` cells). -/
theorem onePath_turns {B : Box} {pi x : Cell} {P : List Cell} (h : onePath B pi x = some P) :
    TurnDens 3 10 P :=
  (gen1_turns _).1 _ _ _ _ h

/-! ## Two-interior and T construction (`≥ 25%` turns, avg run `< 5.0` cells) -/

theorem oneJob_turns {B : Box} {p e : Cell} {rev : Bool} {P : List Cell}
    (h : oneJob B p e rev = some P) : TurnDens 1 4 P := by
  unfold oneJob at h
  by_cases hc : Compat B p e
  · simp only [hc, ↓reduceIte] at h
    cases rev
    · simp only [Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at h
      obtain ⟨P0, h0, rfl⟩ := h
      exact (onePath_turns h0).mono (by omega) (by norm_num)
    · simp only [↓reduceIte, Option.map_eq_some_iff] at h
      obtain ⟨P0, h0, rfl⟩ := h
      exact ((onePath_turns h0).mono (by omega) (by norm_num)).reverse
  · simp [hc] at h

theorem cover2_length {B : Box} {a1 b1 a2 b2 : Cell} {P1 P2 : List Cell}
    (hc : Cover B [(a1, b1), (a2, b2)] [P1, P2]) : P1.length + P2.length = B.w * B.h := by
  have hnd : (P1 ++ P2).Nodup := by simpa using hc.2.1
  have hmem : ∀ p, p ∈ P1 ++ P2 ↔ B.mem p := by simpa using hc.2.2
  have hcard : (P1 ++ P2).toFinset = Finset.Ico B.x0 (B.x0 + B.w) ×ˢ Finset.Ico B.y0 (B.y0 + B.h) := by
    ext p
    simp only [List.mem_toFinset, hmem, Finset.mem_product, Finset.mem_Ico, Box.mem]
    tauto
  have h1 := List.toFinset_card_of_nodup hnd
  rw [hcard, Finset.card_product, Nat.card_Ico, Nat.card_Ico,
    Nat.add_sub_cancel_left, Nat.add_sub_cancel_left, List.length_append] at h1
  exact h1.symm

theorem wTab1_turns {lp : Bool} {U V : ℕ} {a b pa pb : Cell} {z : ZRes} (hU : U < 64)
    (hV : V < 64) (h : wTab1 lp U V a b pa pb = some z) : TurnDens2 1 4 z := by
  unfold wTab1 at h
  obtain ⟨e, he, h⟩ := Option.bind_eq_some_iff.1 h
  have hr := wRow_runE hU hV he
  have hcov := wChk_sound h
  obtain ⟨-, -, c1, c2, -, -⟩ := wcover_facts hcov
  have hlen : z.1.length + z.2.1.length = U * V := by
    simpa [boxO] using cover2_length (B := boxO U V) hcov
  simp only [runE, Bool.and_eq_true, decide_eq_true_eq] at hr
  unfold wTabE wChk at h
  split_ifs at h
  all_goals
    cases h
    unfold TurnDens2
    dsimp only at hlen ⊢
    rw [hlen, turnsL_dirs_decode c1, turnsL_dirs_decode c2, Nat.one_mul]
    exact hr.2

theorem wTabT_turns {lp : Bool} {U V : ℕ} {s t pa pb : Cell} {z : ZRes} (hsm : wSmall U V)
    (h : wTabT lp U V s t pa pb = some z) : TurnDens2 1 4 z := by
  have hU : U < 64 := by unfold wSmall at hsm; omega
  have hV : V < 64 := by unfold wSmall at hsm; omega
  unfold wTabT at h
  split_ifs at h
  · obtain ⟨z0, h0, rfl⟩ := Option.map_eq_some_iff.1 h
    have h0' := wTab1_turns hU hV h0
    unfold TurnDens2 at h0' ⊢
    dsimp only
    rw [List.length_reverse, List.length_reverse, turnsL_dirs_reverse, turnsL_dirs_reverse]
    linarith
  · exact wTab1_turns hU hV h

def GoodWT (goW : Bool → ℕ → ℕ → Cell → Cell → Cell → Cell → Option ZRes) : Prop :=
  ∀ lp U V s t pa pb z, goW lp U V s t pa pb = some z → TurnDens2 1 4 z

theorem wRun_turns {goW : Bool → ℕ → ℕ → Cell → Cell → Cell → Cell → Option ZRes}
    (hg : Two.GoodW goW) (hgt : GoodWT goW) {lp : Bool} {U V : ℕ} {s t pa pb : Cell} {w : Two.WStep}
    {z : ZRes} (h : Two.wRun goW lp U V s t pa pb w = some z) : TurnDens2 1 4 z := by
  cases w with
  | sepx c =>
    simp only [Two.wRun] at h
    split_ifs at h
    · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨P1, h1, P2, h2, rfl⟩ := h
      exact TurnDens2.of_parts (oneJob_turns h1) (oneJob_turns h2)
    · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨P1, h1, P2, h2, rfl⟩ := h
      exact TurnDens2.of_parts (oneJob_turns h1) (oneJob_turns h2)
  | sepy r =>
    simp only [Two.wRun] at h
    split_ifs at h
    · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨P1, h1, P2, h2, rfl⟩ := h
      exact TurnDens2.of_parts (oneJob_turns h1) (oneJob_turns h2)
    · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨P1, h1, P2, h2, rfl⟩ := h
      exact TurnDens2.of_parts (oneJob_turns h1) (oneJob_turns h2)
  | peelx c =>
    simp only [Two.wRun] at h
    split_ifs at h
    · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Two.wBack] at h
      obtain ⟨PR, hPR, ⟨z1, z2, f⟩, hz0, rfl⟩ := h
      have tR : TurnDens 1 4 PR := (cGo_turns hPR).mono (by omega) (by norm_num)
      have tz := (hgt _ _ _ _ _ _ _ _ hz0).translate (d := (c, 0))
      cases f
      · exact tz.ext_right tR
      · exact tz.ext_left tR.reverse
    · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨PR, hPR, ⟨z1, z2, f⟩, hz0, rfl⟩ := h
      have tR : TurnDens 1 4 PR := (cGo_turns hPR).mono (by omega) (by norm_num)
      have tz := hgt _ _ _ _ _ _ _ _ hz0
      cases f
      · exact tz.ext_left tR.reverse
      · exact tz.ext_right tR
  | peely r =>
    simp only [Two.wRun] at h
    split_ifs at h
    · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Two.wBack] at h
      obtain ⟨PR, hPR, ⟨z1, z2, f⟩, hz0, rfl⟩ := h
      have tR : TurnDens 1 4 PR := (cGo_turns hPR).mono (by omega) (by norm_num)
      obtain ⟨-, -, -, -, m1, m2⟩ := wcover_facts (hg _ _ _ _ _ _ _ _ hz0)
      have tz := (hgt _ _ _ _ _ _ _ _ hz0).fto_pair (B := ⟨0, r, U, V - r⟩) (k := (lp, lp)) (sw := !lp) (f := f) m1 m2
      cases f
      · exact tz.ext_right tR
      · exact tz.ext_left tR.reverse
    · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨PR, hPR, ⟨z1, z2, f⟩, hz0, rfl⟩ := h
      have tR : TurnDens 1 4 PR := (cGo_turns hPR).mono (by omega) (by norm_num)
      have tz := hgt _ _ _ _ _ _ _ _ hz0
      cases f
      · exact tz.ext_right tR
      · exact tz.ext_left tR.reverse

theorem wCan_turns {goW : Bool → ℕ → ℕ → Cell → Cell → Cell → Cell → Option ZRes}
    (hg : Two.GoodW goW) (hgt : GoodWT goW) {lp : Bool} {U V : ℕ} {s t pa pb : Cell} {z : ZRes}
    (h : wCan goW lp U V s t pa pb = some z) : TurnDens2 1 4 z := by
  unfold wCan at h
  by_cases hgd : wGuard lp U V s t pa pb
  · simp only [hgd, not_true_eq_false, ↓reduceIte] at h
    split at h
    · rename_i z0 heq
      split_ifs at heq with hsm
      cases h
      exact wTabT_turns hsm heq
    · split_ifs at h
      split at h
      · exact wRun_turns hg hgt h
      · exact absurd h (by simp)
  · simp [hgd] at h

theorem wGo_turns : ∀ n, GoodWT (wGo n)
  | 0 => fun _ _ _ _ _ _ _ _ h => by simp [wGo] at h
  | n + 1 => fun _ _ _ _ _ _ _ _ h => wCan_turns (wGo_sound n) (wGo_turns n) h

theorem tSep_turns {U V : ℕ} {s t : Cell} {c j : ℕ} {P : List Cell}
    (h : tSep U V s t c j = some P) : TurnDens 1 4 P := by
  unfold tSep at h
  split_ifs at h
  · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨P1, h1, P2, h2, rfl⟩ := h
    exact (oneJob_turns h1).append (oneJob_turns h2)
  · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨P1, h1, P2, h2, rfl⟩ := h
    exact (oneJob_turns h1).append (oneJob_turns h2)

theorem tZoom_turns {n U V : ℕ} {s t : Cell} {c r : ℕ} {sp a : Bool} {P : List Cell}
    (h : tZoom n U V s t c r sp a = some P) : TurnDens 1 4 P := by
  by_cases hin : s.1 < c ∧ s.2 < r ∧ t.1 < c ∧ t.2 < r
  swap
  · simp [tZoom, hin] at h
  cases sp
  · simp only [tZoom, hin, and_self, not_true_eq_false, ↓reduceIte, Option.bind_eq_some_iff,
      Option.map_eq_some_iff] at h
    obtain ⟨P1, h1, P2, h2, ⟨z1, z2, f⟩, hz, rfl⟩ := h
    have tA : TurnDens 1 4 P1 := (cGo_turns h1).mono (by omega) (by norm_num)
    have tB : TurnDens 1 4 P2 := (cGo_turns h2).mono (by omega) (by norm_num)
    have tz := wGo_turns n _ _ _ _ _ _ _ _ hz
    cases f
    · simpa only [Bool.false_eq_true, ↓reduceIte, List.append_assoc] using tz.join (tA.append tB)
    · simpa only [↓reduceIte, List.append_assoc] using tz.join (tB.reverse.append tA.reverse)
  · simp only [tZoom, hin, and_self, not_true_eq_false, ↓reduceIte, Bool.true_eq_false,
      Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨P1, h1, P2, h2, ⟨z1, z2, f⟩, hz, rfl⟩ := h
    have tA : TurnDens 1 4 P1 := (cGo_turns h1).mono (by omega) (by norm_num)
    have tB : TurnDens 1 4 P2 := (cGo_turns h2).mono (by omega) (by norm_num)
    have tz := wGo_turns n _ _ _ _ _ _ _ _ hz
    cases f
    · simpa only [Bool.false_eq_true, ↓reduceIte, List.append_assoc] using tz.join (tB.reverse.append tA.reverse)
    · simpa only [↓reduceIte, List.append_assoc] using tz.join (tA.append tB)

theorem tUturn_turns {U V : ℕ} {s t : Cell} {c r : ℕ} {a : Bool} {P : List Cell}
    (h : tUturn U V s t c r a = some P) : TurnDens 1 4 P := by
  by_cases hin : c ≤ s.1 ∧ c ≤ t.1
  swap
  · simp [tUturn, hin] at h
  simp only [tUturn, hin, and_self, not_true_eq_false, ↓reduceIte, Option.bind_eq_some_iff] at h
  obtain ⟨PC, hPC, h⟩ := h
  have tC : TurnDens 1 4 PC := (cGo_turns hPC).mono (by omega) (by norm_num)
  by_cases h1 : s.2 < r ∧ r ≤ t.2
  · simp only [h1, and_self, ↓reduceIte, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨P0, hP0, P1, hP1, rfl⟩ := h
    exact (oneJob_turns hP0).append3 tC (oneJob_turns hP1)
  by_cases h2 : t.2 < r ∧ r ≤ s.2
  · have h1' : ¬ (s.2 < r ∧ r ≤ t.2) := h1
    simp only [h1', h2, and_self, ↓reduceIte, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨P1, hP1, P0, hP0, rfl⟩ := h
    exact (oneJob_turns hP1).append3 tC.reverse (oneJob_turns hP0)
  · simp [h1, h2] at h

theorem tRun_turns {n U V : ℕ} {s t : Cell} {st : TStep} {P : List Cell}
    (h : tRun n U V s t st = some P) : TurnDens 1 4 P := by
  unfold tRun at h
  obtain ⟨Q, hQ, rfl⟩ := Option.map_eq_some_iff.1 h
  have hr : TurnDens 1 4 Q ∧ ∀ p ∈ Q, (boxO (fU (boxO U V) st.frame.2) (fV (boxO U V) st.frame.2)).mem p := by
    cases st with
    | sep sw c j => exact ⟨tSep_turns hQ, (cover1_facts (tSep_sound hQ)).2.2⟩
    | zoom k c r sp a => exact ⟨tZoom_turns hQ, (cover1_facts (tZoom_sound (wGo_sound n) hQ)).2.2⟩
    | uturn k sw c r a => exact ⟨tUturn_turns hQ, (cover1_facts (tUturn_sound hQ)).2.2⟩
  exact hr.1.fto hr.2

/-- **Turn density of T paths**: `|P| ≤ 4 * turnsL (dirs P)` (`≥ 25%` turns,
average straight run `< 5.0` cells). -/
theorem tCan_turns {U V : ℕ} {s t : Cell} {P : List Cell} (h : tCan U V s t = some P) :
    TurnDens 1 4 P := by
  unfold tCan at h
  split_ifs at h
  obtain ⟨st, -, hst⟩ := List.exists_of_findSome?_eq_some h
  exact tRun_turns hst

/-- **Turn density of `stgRules`**: every path returned by the rules has
`|P| ≤ 4 * turnsL (dirs P)` (`≥ 25%` turns, average straight run `< 5.0` cells). -/
theorem stgRules_turns {B : Box} {s t : Cell} {P : List Cell} (h : stgRules B s t = some P) :
    TurnDens 1 4 P := by
  unfold stgRules at h
  split_ifs at h with hinv h1 h2
  · cases h; exact (stPath_turns hinv).mono (by omega) (by norm_num)
  · exact (onePath_turns h).mono (by omega) (by norm_num)
  · obtain ⟨P0, h0, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ((onePath_turns h0).mono (by omega) (by norm_num)).reverse
  · obtain ⟨Q, hQ, rfl⟩ := Option.map_eq_some_iff.1 h
    exact (tCan_turns hQ).translate _

theorem stgPath_turns {B : Box} {s t : Cell} (hw : 20 ≤ B.w) (hh : 20 ≤ B.h)
    (h1 : 4 * B.w ≤ 9 * B.h) (h2 : 4 * B.h ≤ 9 * B.w) (hs : B.mem s) (ht : B.mem t)
    (hst : s ≠ t) (hc : Compat B s t) : TurnDens 1 4 (stgPath B s t) :=
  stgRules_turns (stgPath_rules hw hh h1 h2 hs ht hst hc)

/-! ## Long-box construction: `longPath` and `stgAll` (`≥ 25%` turns, avg run `< 5.0` cells) -/

def GoodLT (a b : ℕ) (go : Box → Cell → Cell → Option (List Cell)) : Prop :=
  ∀ B x y P, go B x y = some P → TurnDens a b P

theorem lcCan_turns {go : Box → Cell → Cell → Option (List Cell)} (hgo : GoodLT 2 5 go)
    {U V : ℕ} {a b : Cell} {P : List Cell} (h : lcCan go U V a b = some P) : TurnDens 2 5 P := by
  unfold lcCan at h
  by_cases hb : V ≤ b.2 + 2
  · simp only [hb, ↓reduceIte, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨P1, h1, P2, h2, rfl⟩ := h
    exact (hgo _ _ _ _ h1).append (hgo _ _ _ _ h2)
  · simp only [hb, ↓reduceIte, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨P1, h1, P2, h2, rfl⟩ := h
    exact (hgo _ _ _ _ h1).append (hgo _ _ _ _ h2)

theorem lcGo_turns : ∀ n, GoodLT 2 5 (lcGo n)
  | 0 => fun _ _ _ _ h => by simp [lcGo] at h
  | n + 1 => by
    intro B a b P h
    unfold lcGo at h
    split_ifs at h with h1 h2
    · cases h; exact stPath_turns h1
    · split at h
      · next k _ ha hb =>
        obtain ⟨Q, hQ, rfl⟩ := Option.map_eq_some_iff.1 h
        exact (lcCan_turns (lcGo_turns n) hQ).fto (cover1_facts (lcCan_sound (lcGo_sound n) hQ)).2.2
      · simp at h

theorem wAt_turns {n : ℕ} {M : Box} {k : Bool × Bool} {sw lp : Bool} {s t pa pb : Cell} {z : ZRes}
    (h : wAt n M k sw lp s t pa pb = some z) : TurnDens2 1 4 z := by
  unfold wAt at h
  split_ifs at h
  obtain ⟨z0, hz0, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨-, -, -, -, m1, m2⟩ := wcover_facts (wGo_sound n _ _ _ _ _ _ _ _ hz0)
  exact (wGo_turns n _ _ _ _ _ _ _ _ hz0).wBack_fto m1 m2

theorem ringJoin_turns {z : ZRes} {Q : List Cell} (hz : TurnDens2 1 4 z) (hQ : TurnDens 1 4 Q) :
    TurnDens 1 4 (ringJoin z Q) := by
  unfold ringJoin
  split_ifs
  · exact hz.join hQ.reverse
  · exact hz.join hQ

theorem ringO_turns {n W ws y0 H V : ℕ} {s t : Cell} {P : List Cell}
    (h : ringO n W ws y0 H V s t = some P) : TurnDens 1 4 P := by
  unfold ringO at h; dsimp only at h
  split_ifs at h
  obtain ⟨pa, -, h⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨pb, -, h⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨z, hz, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨ry, -, h⟩ := List.exists_of_findSome?_eq_some h
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨PS, hPS, PA, hPA, rfl⟩ := h
  have tS : TurnDens 1 4 PS := (lcGo_turns n _ _ _ _ hPS).mono (by omega) (by norm_num)
  have tA : TurnDens 1 4 PA := (lcGo_turns n _ _ _ _ hPA).mono (by omega) (by norm_num)
  exact ringJoin_turns (wAt_turns hz) (tS.append tA)

theorem ringP_turns {n W ws a H V : ℕ} {s t : Cell} {P : List Cell}
    (h : ringP n W ws a H V s t = some P) : TurnDens 1 4 P := by
  unfold ringP at h; dsimp only at h
  split_ifs at h
  obtain ⟨pa, -, h⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨pb, -, h⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨z, hz, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨dy, -, h⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨sy, -, h⟩ := List.exists_of_findSome?_eq_some h
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨PD, hPD, PS, hPS, PA, hPA, rfl⟩ := h
  have tA : TurnDens 1 4 PA := (lcGo_turns n _ _ _ _ hPA).mono (by omega) (by norm_num)
  have tS : TurnDens 1 4 PS := (lcGo_turns n _ _ _ _ hPS).mono (by omega) (by norm_num)
  have tD : TurnDens 1 4 PD := (lcGo_turns n _ _ _ _ hPD).mono (by omega) (by norm_num)
  exact ringJoin_turns (wAt_turns hz) (tA.reverse.append3 tS.reverse tD.reverse)

theorem lsCan_turns {lc ls : Box → Cell → Cell → Option (List Cell)} (hlc : GoodS lc)
    (hlct : GoodLT 2 5 lc) (hlst : GoodLT 1 4 ls) {n U V : ℕ} {p0 x : Cell} {P : List Cell}
    (h : lsCan lc ls n U V p0 x = some P) : TurnDens 1 4 P := by
  unfold lsCan at h; dsimp only at h
  by_cases hg : (boxO U V).mem p0 ∧ (boxO U V).mem x
  swap
  · simp only [hg, not_false_eq_true, ↓reduceIte, reduceCtorEq] at h
  simp only [hg, and_self, not_true_eq_false, ↓reduceIte] at h
  simp only [Option.orElse_eq_some] at h
  rcases h with h | ⟨-, h | ⟨-, h | ⟨-, h | ⟨-, h⟩⟩⟩⟩
  · split_ifs at h
    exact (hlct _ _ _ _ h).mono (by omega) (by norm_num)
  · obtain ⟨ht, -, h⟩ := List.exists_of_findSome?_eq_some h
    split_ifs at h
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨P1, h1, P2, h2, rfl⟩ := h
    have t1 : TurnDens 1 4 P1 := (hlct _ _ _ _ h1).mono (by omega) (by norm_num)
    have t2 : TurnDens 1 4 P2 := (onePath_turns h2).mono (by omega) (by norm_num)
    exact t1.append t2
  · obtain ⟨ws, -, h⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨dh, -, h⟩ := List.exists_of_findSome?_eq_some h
    split_ifs at h
    exact ringO_turns h
  · obtain ⟨Q, hQ, rfl⟩ := Option.map_eq_some_iff.1 h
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
          else none) = some Q → TurnDens 1 4 Q ∧ ∀ y ∈ Q, (boxO U V).mem y := by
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
      obtain ⟨-, -, m1⟩ := cover1_facts (ringO_sound h1)
      have g1 := ringO_guard h1
      obtain ⟨-, -, m0⟩ := cover1_facts (hlc _ _ _ _ h0)
      have t0 : TurnDens 1 4 P0 := (hlct _ _ _ _ h0).mono (by omega) (by norm_num)
      refine ⟨t0.append (ringO_turns h1), ?_⟩
      intro y hy
      rcases List.mem_append.1 hy with hy | hy
      · have := m0 y hy; simp only [Box.mem] at this; simp only [boxO, Box.mem]; omega
      · have := m1 y hy; simp only [Box.mem] at this; simp only [boxO, Box.mem]; omega
    by_cases hm : U / 2 ≤ x.1
    · simp only [hm, decide_true, ↓reduceIte] at hQ ⊢
      obtain ⟨t, m⟩ := key _ _ hQ
      exact t.mirrorO m
    · simp only [hm, decide_false, Bool.false_eq_true, ↓reduceIte] at hQ ⊢
      exact (key _ _ hQ).1
  · obtain ⟨c0, -, h⟩ := List.exists_of_findSome?_eq_some h
    split_ifs at h
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨P1, h1, P2, h2, rfl⟩ := h
    have t1 : TurnDens 1 4 P1 := (hlct _ _ _ _ h1).mono (by omega) (by norm_num)
    exact t1.append (hlst _ _ _ _ h2)

theorem lsGo1_turns : ∀ n, GoodLT 1 4 (lsGo1 n) := by
  intro n B p x P h
  cases n with
  | zero => simp [lsGo1] at h
  | succ n =>
    simp only [lsGo1] at h
    split_ifs at h
    · exact (onePath_turns h).mono (by omega) (by norm_num)
    · split at h
      · simp at h
      · next k hk =>
        obtain ⟨Q, hQ, rfl⟩ := Option.map_eq_some_iff.1 h
        have hn : GoodS (fun _ _ _ => (none : Option (List Cell))) := fun _ _ _ _ h0 => by simp at h0
        have ht := lsCan_turns (lcGo_sound (n + 1)) (lcGo_turns (n + 1))
          (fun _ _ _ _ h0 => by simp at h0) hQ
        have cQ := lsCan_sound (lcGo_sound (n + 1)) hn hQ
        exact ht.fto (cover1_facts cQ).2.2

theorem lsGo_turns : ∀ n, GoodLT 1 4 (lsGo n) := by
  intro n B p x P h
  cases n with
  | zero => simp [lsGo] at h
  | succ n =>
    simp only [lsGo] at h
    split_ifs at h
    · exact (onePath_turns h).mono (by omega) (by norm_num)
    · split at h
      · simp at h
      · next k hk =>
        obtain ⟨Q, hQ, rfl⟩ := Option.map_eq_some_iff.1 h
        have ht := lsCan_turns (lcGo_sound (n + 1)) (lcGo_turns (n + 1)) (lsGo1_turns n) hQ
        have cQ := lsCan_sound (lcGo_sound (n + 1)) (lsGo1_sound n) hQ
        exact ht.fto (cover1_facts cQ).2.2

theorem ltSplit_turns {n U V : ℕ} {s t : Cell} {P : List Cell} (h : ltSplit n U V s t = some P) :
    TurnDens 1 4 P := by
  unfold ltSplit at h; dsimp only at h
  obtain ⟨Q, hQ, rfl⟩ := Option.map_eq_some_iff.1 h
  generalize (if s.2 ≤ t.2 then s else t) = lo at hQ
  generalize (if s.2 ≤ t.2 then t else s) = hi at hQ
  have key : TurnDens 1 4 Q := by
    obtain ⟨m, -, hQ⟩ := List.exists_of_findSome?_eq_some hQ
    split_ifs at hQ
    obtain ⟨jx, -, hQ⟩ := List.exists_of_findSome?_eq_some hQ
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hQ
    obtain ⟨P1, h1, P2, h2, rfl⟩ := hQ
    exact (lsGo_turns n _ _ _ _ h1).reverse.append (lsGo_turns n _ _ _ _ h2)
  split_ifs
  · exact key
  · exact key.reverse

theorem bandCan_turns {n U V : ℕ} {s t : Cell} {P : List Cell} (h : bandCan n U V s t = some P) :
    TurnDens 1 4 P := by
  unfold bandCan at h; dsimp only at h
  obtain ⟨dh, -, h⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨da, -, h⟩ := List.exists_of_findSome?_eq_some h
  generalize max 4 (if min s.2 t.2 ≤ max 8 ((U + 2) / 3) then max (max s.2 t.2 + 1) (U / 3)
    else max (max s.2 t.2 - min s.2 t.2 + 1) (U / 3)) + dh = H at h
  generalize (if min s.2 t.2 ≤ max 8 ((U + 2) / 3) then 0 else clampN (min s.2 t.2 -
    (H - (max s.2 t.2 - min s.2 t.2 + 1)) / 2) (max 8 ((U + 2) / 3)) (V - 4 - H) + da) = a at h
  split_ifs at h
  · generalize max 4 ((H + 2) / 3) = cw at h
    obtain ⟨d1, -, h⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨d2, -, h⟩ := List.exists_of_findSome?_eq_some h
    generalize max (max (s.1 + 1) cw) (min (U / 3) (t.1 - cw)) + d1 = c1 at h
    split_ifs at h
    obtain ⟨u, -, h⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨v, -, h⟩ := List.exists_of_findSome?_eq_some h
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨P1, h1, P2, h2, P3, h3, rfl⟩ := h
    have t1 : TurnDens 1 4 P1 := (onePath_turns h1).mono (by omega) (by norm_num)
    have t2 : TurnDens 1 4 P2 := (lcGo_turns n _ _ _ _ h2).mono (by omega) (by norm_num)
    have t3 : TurnDens 1 4 P3 := (onePath_turns h3).mono (by omega) (by norm_num)
    exact t1.reverse.append3 t2 t3
  · generalize max 4 ((H + 2) / 3) = cw at h
    obtain ⟨d1, -, h⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨d2, -, h⟩ := List.exists_of_findSome?_eq_some h
    generalize max (max (s.1 + 1) cw) (min (U / 3) (t.1 - cw)) + d1 = c1 at h
    generalize min (min t.1 (U - cw)) (max (U - U / 3) (c1 + cw)) - d2 = c2 at h
    split_ifs at h
    obtain ⟨u, -, h⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨v, -, h⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨z, -, h⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨y, -, h⟩ := List.exists_of_findSome?_eq_some h
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨P1, h1, P2, h2, P3, h3, P4, h4, P5, h5, rfl⟩ := h
    have t1 : TurnDens 1 4 P1 := (onePath_turns h1).mono (by omega) (by norm_num)
    have t3 : TurnDens 1 4 P3 := (cGo_turns h3).mono (by omega) (by norm_num)
    have t5 : TurnDens 1 4 P5 := (onePath_turns h5).mono (by omega) (by norm_num)
    exact ((t1.reverse.append (lsGo_turns n _ _ _ _ h2)).append t3).append3
      (lsGo_turns n _ _ _ _ h4).reverse t5

theorem ringCan_turns {n U V : ℕ} {s t : Cell} {P : List Cell} (h : ringCan n U V s t = some P) :
    TurnDens 1 4 P := by
  unfold ringCan at h; dsimp only at h
  obtain ⟨ws, -, h⟩ := List.exists_of_findSome?_eq_some h
  split_ifs at h
  simp only [Option.orElse_eq_some] at h
  rcases h with h | ⟨-, h⟩
  · obtain ⟨dh, -, h⟩ := List.exists_of_findSome?_eq_some h
    split_ifs at h
    exact ringO_turns h
  · obtain ⟨dh, -, h⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨da, -, h⟩ := List.exists_of_findSome?_eq_some h
    split_ifs at h <;> exact ringP_turns h

theorem bandPart_turns {n U V : ℕ} {f1 f2 : Cell} {Q : List Cell}
    (h : (if f1.1 < f2.1 then bandCan n U V f1 f2
      else if f2.1 < f1.1 then (bandCan n U V f2 f1).map List.reverse else none) = some Q) :
    TurnDens 1 4 Q := by
  split_ifs at h
  · exact bandCan_turns h
  · obtain ⟨R, hR, rfl⟩ := Option.map_eq_some_iff.1 h
    exact (bandCan_turns hR).reverse

theorem ringPart_turns {n U V : ℕ} {f1 f2 : Cell} {Q : List Cell}
    (h : ([false, true].findSome? fun sd =>
         if sd then (ringCan n U V (ffr (boxO U V) (true, false) false f1)
            (ffr (boxO U V) (true, false) false f2)).map (List.map (ffr (boxO U V) (true, false) false))
         else ringCan n U V f1 f2) = some Q) :
    TurnDens 1 4 Q := by
  obtain ⟨sd, -, h⟩ := List.exists_of_findSome?_eq_some h
  split_ifs at h
  · obtain ⟨R, hR, rfl⟩ := Option.map_eq_some_iff.1 h
    exact (ringCan_turns hR).mirrorO (cover1_facts (ringCan_sound hR)).2.2
  · exact ringCan_turns h

theorem ltCan_turns {n U V : ℕ} {s t : Cell} {P : List Cell} (h : ltCan n U V s t = some P) :
    TurnDens 1 4 P := by
  unfold ltCan at h; dsimp only at h
  by_cases hg : (boxO U V).mem s ∧ (boxO U V).mem t
  swap
  · simp only [hg, not_false_eq_true, ↓reduceIte, reduceCtorEq] at h
  simp only [hg, and_self, not_true_eq_false, ↓reduceIte] at h
  obtain ⟨hs, ht⟩ := hg
  simp only [Option.orElse_eq_some] at h
  rcases h with h | ⟨-, h⟩
  · exact ltSplit_turns h
  · obtain ⟨fl, -, h⟩ := List.exists_of_findSome?_eq_some h
    simp only [Option.orElse_eq_some] at h
    cases fl
    · simp only [Bool.false_eq_true, ↓reduceIte, Option.map_id'] at h
      rcases h with h | ⟨-, h⟩
      · exact bandPart_turns h
      · exact ringPart_turns h
    · simp only [↓reduceIte] at h
      rcases h with h | ⟨-, h⟩
      · obtain ⟨Q, hQ, rfl⟩ := Option.map_eq_some_iff.1 h
        exact (bandPart_turns hQ).mirrorO (cover1_facts (bandPart_sound hQ)).2.2
      · obtain ⟨Q, hQ, rfl⟩ := Option.map_eq_some_iff.1 h
        have hs' := ffr_mem (B := boxO U V) (k := (false, true)) (sw := false) hs
        have ht' := ffr_mem (B := boxO U V) (k := (false, true)) (sw := false) ht
        exact (ringPart_turns hQ).mirrorO (cover1_facts (ringPart_sound hs' ht' hQ)).2.2

theorem ltGo_turns {B : Box} {s t : Cell} {P : List Cell} (h : ltGo B s t = some P) :
    TurnDens 1 4 P := by
  unfold ltGo at h; dsimp only at h
  by_cases hg : B.mem s ∧ B.mem t
  swap
  · simp only [hg, not_false_eq_true, ↓reduceIte, reduceCtorEq] at h
  simp only [hg, and_self, not_true_eq_false, ↓reduceIte] at h
  obtain ⟨Q, hQ, rfl⟩ := Option.map_eq_some_iff.1 h
  exact (ltCan_turns hQ).fto (cover1_facts (ltCan_sound hQ)).2.2

/-- **Turn density of long-box paths**: `|P| ≤ 4 * turnsL (dirs P)` (`≥ 25%`
turns, average straight run `< 5.0` cells). -/
theorem longPath_turns {B : Box} {s t : Cell} {P : List Cell} (h : longPath B s t = some P) :
    TurnDens 1 4 P := by
  unfold longPath at h
  split_ifs at h
  · exact lsGo_turns _ _ _ _ _ h
  · obtain ⟨Q, hQ, rfl⟩ := Option.map_eq_some_iff.1 h
    exact (lsGo_turns _ _ _ _ _ hQ).reverse
  · exact ltGo_turns h

/-- **Turn density of `stgAll` (all boxes with both sides at least 20)**:
`|P| ≤ 4 * turnsL (dirs P)` (`≥ 25%` turns, average straight run `< 5.0` cells). -/
theorem stgAll_turns {B : Box} {s t : Cell} (hw : 20 ≤ B.w) (hh : 20 ≤ B.h)
    (hs : B.mem s) (ht : B.mem t) (hst : s ≠ t) (hc : Compat B s t) :
    TurnDens 1 4 (stgAll B s t) := by
  unfold stgAll
  split_ifs with ha
  · exact stgPath_turns hw hh ha.1 ha.2 hs ht hst hc
  · have h20 : 20 ≤ min B.w B.h := by omega
    have hV : 9 * min B.w B.h < 4 * max B.w B.h := by omega
    obtain ⟨P, hP⟩ := Option.isSome_iff_exists.1 (longPath_complete h20 hV hs ht hst hc)
    rw [hP, Option.getD_some]
    exact longPath_turns hP

/-! ## Narrow-box tiled crinkly excursions (`≥ 1/6` turns, avg run `< 7.0` cells) -/

theorem turnsL_append_cons_le {α : Type*} [DecidableEq α] (L1 L2 : List α) (x : α) :
    turnsL (L1 ++ x :: L2) ≤ turnsL L1 + turnsL L2 + 2 := by
  induction L1 with
  | nil =>
    cases L2 with
    | nil => simp [turnsL]
    | cons y L2' => simp only [List.nil_append, turnsL]; split_ifs <;> omega
  | cons a L1' ih =>
    cases L1' with
    | nil =>
      cases L2 with
      | nil => simp only [List.cons_append, List.nil_append, turnsL]; split_ifs <;> omega
      | cons y L2' => simp only [List.cons_append, List.nil_append, turnsL]; split_ifs <;> omega
    | cons b L1'' =>
      simp only [List.cons_append, turnsL] at ih ⊢
      omega

theorem turnsL_splice {A B' Q : List Cell} {c c' : Cell} :
    turnsL (dirs (A ++ c :: c' :: B')) + turnsL (dirs Q) ≤
      turnsL (dirs (A ++ c :: (Q ++ c' :: B'))) + 2 := by
  have hP : dirs (A ++ c :: c' :: B') = dirs (A ++ [c]) ++ dvec c c' :: dirs (c' :: B') := by
    have e : A ++ c :: c' :: B' = (A ++ [c]) ++ (c' :: B') := by simp
    rw [e, dirs_append (u := c) (v := c') (by simp) rfl]
  have h1 : turnsL (dirs (A ++ c :: c' :: B')) ≤
      turnsL (dirs (A ++ [c])) + turnsL (dirs (c' :: B')) + 2 := by
    rw [hP]; exact turnsL_append_cons_le _ _ _
  have hX : A ++ c :: (Q ++ c' :: B') = (A ++ [c]) ++ Q ++ (c' :: B') := by simp [List.append_assoc]
  have h2 := turnsL_dirs_append' ((A ++ [c]) ++ Q) (c' :: B')
  have h3 := turnsL_dirs_append' (A ++ [c]) Q
  rw [hX]
  omega

theorem excTileGo_turns : ∀ (fuel U H : ℕ), 4 ≤ U → H % 2 = 0 → minExcH U ≤ H → H ≤ fuel →
    TurnDens 1 6 (excTileGo fuel U H)
  | 0, U, H, _, _, hm, hf => by have := (minExcH_facts U).1; omega
  | fuel + 1, U, H, hU, hev, hm, hf => by
    obtain ⟨m4, mev, m3, -, m23, mho⟩ := minExcH_facts U
    unfold excTileGo
    split_ifs with hsm
    · have hHU : H ≤ 3 * U := by unfold singleMax at hsm; omega
      obtain ⟨P, hP, -⟩ := onePath_spec (exc_invS hU (by omega) (by omega) hHU hev)
      rw [hP, Option.getD_some]
      exact (onePath_turns hP).mono (by omega) (by norm_num)
    · dsimp only
      have h2m : 2 * minExcH U < H := by unfold singleMax at hsm; omega
      generalize hh1 : (if H - (U + U % 2) < minExcH U then H / 2 - (H / 2) % 2 else U + U % 2) = h1
      have h1f : minExcH U ≤ h1 ∧ h1 % 2 = 0 ∧ h1 ≤ 3 * U ∧
          minExcH U ≤ H - h1 ∧ (H - h1) % 2 = 0 ∧ H - h1 ≤ fuel := by
        rw [← hh1]; split_ifs <;> omega
      obtain ⟨Pbot, hPbot, cBot⟩ := onePath_spec (exc_invS hU (by omega) (by omega) h1f.2.2.1 h1f.2.1)
      rw [hPbot, Option.getD_some]
      have tBot : TurnDens 3 10 Pbot := onePath_turns hPbot
      have lenBot : 16 ≤ Pbot.length := by
        have hlen := cover_length cBot
        simp only [boxO] at hlen
        have h1ge4 : 4 ≤ h1 := by omega
        nlinarith
      have cTop0 := excTileGo_cover fuel U (H - h1) hU h1f.2.2.2.2.1 h1f.2.2.2.1 h1f.2.2.2.2.2
      have tTop0 := excTileGo_turns fuel U (H - h1) hU h1f.2.2.2.2.1 h1f.2.2.2.1 h1f.2.2.2.2.2
      have hmTop0 : ∀ x ∈ excTileGo fuel U (H - h1),
          (boxO (fU ⟨0, h1, U, H - h1⟩ false) (fV ⟨0, h1, U, H - h1⟩ false)).mem x :=
        fun x hx => by simpa [fU, fV, boxO] using (cover1_facts cTop0).2.2 x hx
      have cTop : Cover ⟨0, h1, U, H - h1⟩ [((U - 1, h1), (U - 2, h1))]
          [(excTileGo fuel U (H - h1)).map (StGilbert.fto ⟨0, h1, U, H - h1⟩ (true, false) false)] := by
        have cf := Cover.frame (B := ⟨0, h1, U, H - h1⟩) (true, false) false
          (by simpa [fU, fV, boxO] using cTop0)
        simpa [StGilbert.fto] using cf
      have tTop : TurnDens 1 6
          ((excTileGo fuel U (H - h1)).map (StGilbert.fto ⟨0, h1, U, H - h1⟩ (true, false) false)) :=
        tTop0.fto hmTop0
      have hnb := nb_corner_topR (y0 := 0) (U := U) (h := h1) (by omega) (by omega)
      simp only [Nat.zero_add] at hnb
      obtain ⟨-, A, B', ⟨hPb, hsp⟩ | ⟨hPb, hsp⟩⟩ := splice_cover (Big := boxO U H) cBot cTop
        (by intro e; rw [Prod.ext_iff] at e; simp only at e; omega)
        (by intro e; rw [Prod.ext_iff] at e; simp only at e; omega)
        (by simp only [boxO, Box.mem]; omega)
        (by intro e; rw [Prod.ext_iff] at e; simp only at e; omega)
        hnb (by unfold Adj; omega) (by unfold Adj; omega)
        (fun p => by simp only [boxO, Box.mem]; omega)
        (fun p => by simp only [boxO, Box.mem]; omega)
      · rw [hsp]
        have hts := turnsL_splice (A := A) (B' := B')
          (Q := (excTileGo fuel U (H - h1)).map (StGilbert.fto ⟨0, h1, U, H - h1⟩ (true, false) false))
          (c := (U - 1, h1 - 1)) (c' := (U - 2, h1 - 1))
        rw [← hPb] at hts
        have hlen : (A ++ (U - 1, h1 - 1) ::
            ((excTileGo fuel U (H - h1)).map (StGilbert.fto ⟨0, h1, U, H - h1⟩ (true, false) false) ++
              (U - 2, h1 - 1) :: B')).length =
            Pbot.length + ((excTileGo fuel U (H - h1)).map
              (StGilbert.fto ⟨0, h1, U, H - h1⟩ (true, false) false)).length := by
          rw [hPb]; simp; omega
        unfold TurnDens at tBot tTop ⊢
        omega
      · rw [hsp]
        have hts := turnsL_splice (A := A) (B' := B')
          (Q := ((excTileGo fuel U (H - h1)).map (StGilbert.fto ⟨0, h1, U, H - h1⟩ (true, false) false)).reverse)
          (c := (U - 2, h1 - 1)) (c' := (U - 1, h1 - 1))
        rw [← hPb, turnsL_dirs_reverse] at hts
        have hlen : (A ++ (U - 2, h1 - 1) ::
            (((excTileGo fuel U (H - h1)).map (StGilbert.fto ⟨0, h1, U, H - h1⟩ (true, false) false)).reverse ++
              (U - 1, h1 - 1) :: B')).length =
            Pbot.length + ((excTileGo fuel U (H - h1)).map
              (StGilbert.fto ⟨0, h1, U, H - h1⟩ (true, false) false)).length := by
          rw [hPb]; simp; omega
        unfold TurnDens at tBot tTop ⊢
        omega

/-- **Turn density of narrow-box tiled crinkly excursions**:
`|excTile U H| ≤ 6 * turnsL (dirs (excTile U H))` (`≥ 1/6` turns, average
straight run `< 7.0` cells). -/
theorem excTile_turns {U H : ℕ} (hU : 4 ≤ U) (hev : H % 2 = 0) (hm : minExcH U ≤ H) :
    TurnDens 1 6 (excTile U H) :=
  excTileGo_turns H U H hU hev hm le_rfl

end StGilbert
