/-
SPDX-License-Identifier: CC0-1.0
Dedicated to the public domain under CC0 1.0 Universal.
-/
import StGilbert.Basic
import Mathlib.Data.List.Nodup

/-!
# The invariant of a corner job, and the symmetries of a box

`Inv1 B a b`: the box has both sides at least 4 and aspect at most 3, `a`
and `b` are colour compatible, and each sits at a corner of `B` or next to
it along the border, at two different corners.

`Cover.map` moves a cover along a map that is a bijection of boxes and keeps
adjacency. It is used with translation, transposition (`Box.T`) and the
left-right mirror of a box (`Box.refl`). `Cover.reverse` reverses a
one-path cover.
-/

namespace StGilbert

/-- Colour of a cell in the checkerboard colouring. -/
def col (p : Cell) : ℕ := (p.1 + p.2) % 2

/-- Colour compatibility of the ends of a one-path job: in a box of odd area
both ends have the colour of the corner cells, otherwise the ends have
different colours. -/
def Compat (B : Box) (a b : Cell) : Prop :=
  ((B.w % 2 = 1 ∧ B.h % 2 = 1) → col a = (B.x0 + B.y0) % 2 ∧ col b = (B.x0 + B.y0) % 2) ∧
  (¬ (B.w % 2 = 1 ∧ B.h % 2 = 1) → col a ≠ col b)

instance (B : Box) (a b : Cell) : Decidable (Compat B a b) := by
  unfold Compat; infer_instance

/-- Both sides at least 4, aspect at most 3. -/
def ShapeOK (B : Box) : Prop := 4 ≤ B.w ∧ 4 ≤ B.h ∧ B.w ≤ 3 * B.h ∧ B.h ≤ 3 * B.w

/-- `p` is in `B` within distance 1 of corner `k`. `k.1` selects the right
column, `k.2` the top row. -/
def NearC (B : Box) (k : Bool × Bool) (p : Cell) : Prop :=
  B.mem p ∧
  (cond k.1 (B.x0 + B.w - (p.1 + 1)) (p.1 - B.x0)) +
  (cond k.2 (B.y0 + B.h - (p.2 + 1)) (p.2 - B.y0)) ≤ 1

/-- The invariant of a one-path corner job. -/
def Inv1 (B : Box) (a b : Cell) : Prop :=
  ShapeOK B ∧ Compat B a b ∧ ∃ ka kb : Bool × Bool, ka ≠ kb ∧ NearC B ka a ∧ NearC B kb b

theorem Inv1.symm {B : Box} {a b : Cell} (h : Inv1 B a b) : Inv1 B b a := by
  obtain ⟨hs, ⟨hc1, hc2⟩, ka, kb, hne, ha, hb⟩ := h
  refine ⟨hs, ⟨fun h => ⟨(hc1 h).2, (hc1 h).1⟩, fun h => Ne.symm (hc2 h)⟩, kb, ka, hne.symm, hb, ha⟩

/-! ## Covers under maps -/

theorem IsPathFT.map {P : List Cell} {a b : Cell} (f : Cell → Cell) (hP : IsPathFT P a b)
    (hadj : ∀ p ∈ P, ∀ q ∈ P, Adj p q → Adj (f p) (f q)) :
    IsPathFT (P.map f) (f a) (f b) := by
  obtain ⟨h1, h2, h3⟩ := hP
  refine ⟨by simp [List.head?_map, h1], by simp [List.getLast?_map, h2], ?_⟩
  exact (List.isChain_map f).2 (h3.imp_of_mem_imp (fun p q hp hq h => hadj p hp q hq h))

theorem forall₂_paths_map (f : Cell → Cell) {R : Cell → Prop}
    (hadj : ∀ p q, R p → R q → Adj p q → Adj (f p) (f q)) :
    ∀ {J : List (Cell × Cell)} {S : List (List Cell)},
      List.Forall₂ (fun e P => IsPathFT P e.1 e.2) J S → (∀ P ∈ S, ∀ p ∈ P, R p) →
      List.Forall₂ (fun e P => IsPathFT P e.1 e.2) (J.map (fun e => (f e.1, f e.2)))
        (S.map (List.map f))
  | [], [], _, _ => List.Forall₂.nil
  | _ :: _, _ :: _, List.Forall₂.cons h1 h2, hR => by
    refine List.Forall₂.cons ?_ (forall₂_paths_map f hadj h2 (fun P hP => hR P (by simp [hP])))
    exact h1.map f (fun p hp q hq => hadj p q (hR _ (by simp) p hp) (hR _ (by simp) q hq))

theorem Cover.map {B B' : Box} {J : List (Cell × Cell)} {S : List (List Cell)}
    (f : Cell → Cell)
    (hadj : ∀ p q, B.mem p → B.mem q → Adj p q → Adj (f p) (f q))
    (hinj : ∀ p q, B.mem p → B.mem q → f p = f q → p = q)
    (hmem : ∀ q, B'.mem q ↔ ∃ p, B.mem p ∧ f p = q)
    (h : Cover B J S) :
    Cover B' (J.map (fun e => (f e.1, f e.2))) (S.map (List.map f)) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hR : ∀ P ∈ S, ∀ p ∈ P, B.mem p := fun P hP p hp =>
    (h3 p).1 (List.mem_flatten.2 ⟨P, hP, hp⟩)
  have hfl : (S.map (List.map f)).flatten = S.flatten.map f := by
    rw [List.map_flatten]
  refine ⟨forall₂_paths_map f hadj h1 hR, ?_, ?_⟩
  · rw [hfl]
    exact List.Nodup.map_on (fun p hp q hq hpq => hinj p q ((h3 p).1 hp) ((h3 q).1 hq) hpq) h2
  · intro q
    rw [hfl, List.mem_map, hmem q]
    constructor
    · rintro ⟨p, hp, rfl⟩; exact ⟨p, (h3 p).1 hp, rfl⟩
    · rintro ⟨p, hp, rfl⟩; exact ⟨p, (h3 p).2 hp, rfl⟩

theorem Cover.reverse {B : Box} {a b : Cell} {P : List Cell} (h : Cover B [(a, b)] [P]) :
    Cover B [(b, a)] [P.reverse] := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨⟨hh, hl, hc⟩, -⟩ := List.forall₂_cons.1 h1
  refine ⟨List.Forall₂.cons ⟨?_, ?_, ?_⟩ List.Forall₂.nil, ?_, ?_⟩
  · rw [List.head?_reverse]; exact hl
  · rw [List.getLast?_reverse]; exact hh
  · exact List.isChain_reverse.2 (hc.imp fun p q h => h.symm)
  · simpa using List.nodup_reverse.2 (by simpa using h2)
  · intro p; have := h3 p; simpa using this

/-! ## Translation -/

/-- Translation by `o`. -/
def tr (o : Cell) (p : Cell) : Cell := (p.1 + o.1, p.2 + o.2)

theorem Cover.translate {w h : ℕ} {J : List (Cell × Cell)} {S : List (List Cell)} (o : Cell)
    (hc : Cover ⟨0, 0, w, h⟩ J S) :
    Cover ⟨o.1, o.2, w, h⟩ (J.map (fun e => (tr o e.1, tr o e.2))) (S.map (List.map (tr o))) := by
  refine hc.map (tr o) ?_ ?_ ?_
  · intro p q _ _ h; unfold Adj tr at *; simp only at *; omega
  · intro p q _ _ h; simp only [tr, Prod.mk.injEq] at h; exact Prod.ext (by omega) (by omega)
  · intro q
    simp only [Box.mem, tr]
    constructor
    · intro hq; exact ⟨(q.1 - o.1, q.2 - o.2), by simp only; omega, Prod.ext (by simp only; omega) (by simp only; omega)⟩
    · rintro ⟨p, hp, rfl⟩; simp only; omega

/-! ## Transposition -/

/-- The transposed box. -/
def Box.T (B : Box) : Box := ⟨B.y0, B.x0, B.h, B.w⟩

theorem Cover.transpose {B : Box} {J : List (Cell × Cell)} {S : List (List Cell)}
    (hc : Cover B J S) :
    Cover B.T (J.map (fun e => (e.1.swap, e.2.swap))) (S.map (List.map Prod.swap)) := by
  refine hc.map Prod.swap ?_ ?_ ?_
  · intro p q _ _ h; unfold Adj at *; simp only [Prod.fst_swap, Prod.snd_swap]; omega
  · intro p q _ _ h; exact Prod.swap_injective h
  · intro q
    simp only [Box.mem, Box.T]
    constructor
    · intro hq; exact ⟨q.swap, by simp only [Prod.fst_swap, Prod.snd_swap]; omega, Prod.swap_swap q⟩
    · rintro ⟨p, hp, rfl⟩; simp only [Prod.fst_swap, Prod.snd_swap]; omega

theorem Box.T_T (B : Box) : B.T.T = B := rfl

theorem Inv1.transpose {B : Box} {a b : Cell} (h : Inv1 B a b) : Inv1 B.T a.swap b.swap := by
  obtain ⟨⟨s1, s2, s3, s4⟩, ⟨hc1, hc2⟩, ⟨kax, kay⟩, ⟨kbx, kby⟩, hne, ⟨ham, had⟩, ⟨hbm, hbd⟩⟩ := h
  refine ⟨⟨s2, s1, s4, s3⟩, ⟨?_, ?_⟩, (kay, kax), (kby, kbx), ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro hh; have := hc1 (by simp only [Box.T] at hh; omega)
    simp only [col, Prod.fst_swap, Prod.snd_swap, Box.T] at this ⊢; omega
  · intro hh; have := hc2 (by simp only [Box.T] at hh; omega)
    simp only [col, Prod.fst_swap, Prod.snd_swap] at this ⊢; omega
  · intro hk; apply hne; simp only [Prod.mk.injEq] at hk ⊢; exact ⟨hk.2, hk.1⟩
  · simp only [Box.mem, Box.T, Prod.fst_swap, Prod.snd_swap] at ham ⊢; omega
  · cases kax <;> cases kay <;> simp only [cond, Box.T, Prod.fst_swap, Prod.snd_swap] at had ⊢ <;> omega
  · simp only [Box.mem, Box.T, Prod.fst_swap, Prod.snd_swap] at hbm ⊢; omega
  · cases kbx <;> cases kby <;> simp only [cond, Box.T, Prod.fst_swap, Prod.snd_swap] at hbd ⊢ <;> omega

/-! ## Left-right mirror -/

/-- The mirror image of `p` in the vertical midline of `B`. -/
def Box.refl (B : Box) (p : Cell) : Cell := (2 * B.x0 + B.w - (p.1 + 1), p.2)

theorem Box.refl_refl {B : Box} {p : Cell} (hp : B.mem p) : B.refl (B.refl p) = p := by
  unfold Box.refl Box.mem at *; exact Prod.ext (by simp only; omega) rfl

theorem Cover.mirror {B : Box} {J : List (Cell × Cell)} {S : List (List Cell)}
    (hc : Cover B J S) :
    Cover B (J.map (fun e => (B.refl e.1, B.refl e.2))) (S.map (List.map B.refl)) := by
  refine hc.map B.refl ?_ ?_ ?_
  · intro p q hp hq h; unfold Adj Box.refl Box.mem at *; simp only at *; omega
  · intro p q hp hq h
    unfold Box.refl Box.mem at *; simp only [Prod.mk.injEq] at h; exact Prod.ext (by omega) h.2
  · intro q
    constructor
    · intro hq
      refine ⟨B.refl q, ?_, Box.refl_refl hq⟩
      unfold Box.refl Box.mem at *; simp only; omega
    · rintro ⟨p, hp, rfl⟩; unfold Box.refl Box.mem at *; simp only; omega

theorem Inv1.mirror {B : Box} {a b : Cell} (h : Inv1 B a b) : Inv1 B (B.refl a) (B.refl b) := by
  obtain ⟨hs, ⟨hc1, hc2⟩, ⟨kax, kay⟩, ⟨kbx, kby⟩, hne, ⟨ham, had⟩, ⟨hbm, hbd⟩⟩ := h
  unfold Box.mem at ham hbm
  refine ⟨hs, ⟨?_, ?_⟩, (!kax, kay), (!kbx, kby), ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro hh; have := hc1 hh; simp only [col, Box.refl] at this ⊢; omega
  · intro hh; have := hc2 hh; simp only [col, Box.refl] at this ⊢; omega
  · intro hk; apply hne; simp only [Prod.mk.injEq, Bool.not_inj_iff] at hk ⊢; exact hk
  · unfold Box.mem Box.refl; simp only; omega
  · cases kax <;> simp only [cond, Box.refl, Bool.not_false, Bool.not_true] at had ⊢ <;> omega
  · unfold Box.mem Box.refl; simp only; omega
  · cases kbx <;> simp only [cond, Box.refl, Bool.not_false, Bool.not_true] at hbd ⊢ <;> omega

/-! ## Top-bottom mirror -/

/-- The mirror image of `p` in the horizontal midline of `B`. -/
def Box.reflY (B : Box) (p : Cell) : Cell := (p.1, 2 * B.y0 + B.h - (p.2 + 1))

theorem Box.reflY_reflY {B : Box} {p : Cell} (hp : B.mem p) : B.reflY (B.reflY p) = p := by
  unfold Box.reflY Box.mem at *; exact Prod.ext rfl (by simp only; omega)

theorem Cover.mirrorY {B : Box} {J : List (Cell × Cell)} {S : List (List Cell)}
    (hc : Cover B J S) :
    Cover B (J.map (fun e => (B.reflY e.1, B.reflY e.2))) (S.map (List.map B.reflY)) := by
  refine hc.map B.reflY ?_ ?_ ?_
  · intro p q hp hq h; unfold Adj Box.reflY Box.mem at *; simp only at *; omega
  · intro p q hp hq h
    unfold Box.reflY Box.mem at *; simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 (by omega)
  · intro q
    constructor
    · intro hq
      refine ⟨B.reflY q, ?_, Box.reflY_reflY hq⟩
      unfold Box.reflY Box.mem at *; simp only; omega
    · rintro ⟨p, hp, rfl⟩; unfold Box.reflY Box.mem at *; simp only; omega

theorem Inv1.mirrorY {B : Box} {a b : Cell} (h : Inv1 B a b) : Inv1 B (B.reflY a) (B.reflY b) := by
  obtain ⟨hs, ⟨hc1, hc2⟩, ⟨kax, kay⟩, ⟨kbx, kby⟩, hne, ⟨ham, had⟩, ⟨hbm, hbd⟩⟩ := h
  unfold Box.mem at ham hbm
  refine ⟨hs, ⟨?_, ?_⟩, (kax, !kay), (kbx, !kby), ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro hh; have := hc1 hh; simp only [col, Box.reflY] at this ⊢; omega
  · intro hh; have := hc2 hh; simp only [col, Box.reflY] at this ⊢; omega
  · intro hk; apply hne; simp only [Prod.mk.injEq, Bool.not_inj_iff] at hk ⊢; exact hk
  · unfold Box.mem Box.reflY; simp only; omega
  · cases kay <;> simp only [cond, Box.reflY, Bool.not_false, Bool.not_true] at had ⊢ <;> omega
  · unfold Box.mem Box.reflY; simp only; omega
  · cases kby <;> simp only [cond, Box.reflY, Bool.not_false, Bool.not_true] at hbd ⊢ <;> omega

/-- Moving a job to the box at the origin. -/
theorem Inv1.toOrigin {B : Box} {a b : Cell} (h : Inv1 B a b) :
    Inv1 ⟨0, 0, B.w, B.h⟩ (a.1 - B.x0, a.2 - B.y0) (b.1 - B.x0, b.2 - B.y0) := by
  obtain ⟨hs, ⟨hc1, hc2⟩, ⟨kax, kay⟩, ⟨kbx, kby⟩, hne, ⟨ham, had⟩, ⟨hbm, hbd⟩⟩ := h
  unfold Box.mem at ham hbm
  refine ⟨hs, ⟨?_, ?_⟩, (kax, kay), (kbx, kby), hne, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro hh; have := hc1 hh; simp only [col] at this ⊢; omega
  · intro hh; have := hc2 hh; simp only [col] at this ⊢; omega
  · unfold Box.mem; simp only; omega
  · cases kax <;> cases kay <;> simp only [cond] at had ⊢ <;> omega
  · unfold Box.mem; simp only; omega
  · cases kbx <;> cases kby <;> simp only [cond] at hbd ⊢ <;> omega

end StGilbert
