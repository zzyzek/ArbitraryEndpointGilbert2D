/-
SPDX-License-Identifier: CC0-1.0
Dedicated to the public domain under CC0 1.0 Universal.
-/
import StGilbert.Leaf

/-!
# The corner construction

`stPath B a b` is a path from `a` to `b` through every cell of `B`, built by
recursive cuts, for every one-path corner job (`Inv1 B a b`). Main theorem:
`stPath_cover`.

A box with `h ≤ w` and `w ≤ 11` is a leaf (stored path). A box with `w < h`
is transposed. A larger box with `h ≤ w`, after mirroring left-right if both
ends are at the right, is cut by one of three rules; `a` is taken to be the
end at the left (rule 1) or at the bottom left (rules 2a, 2b), otherwise the
ends are exchanged and the result reversed.

* Rule 1, one end at the left, one at the right: a vertical cut near the
  middle (`cut1`), even when `h` is odd. The junction is in the bottom row or
  the one above, of the colour opposite to `a`.
* Rule 2a, both ends at the left, when the halves keep aspect at most 3
  (`Ok2a`): a horizontal cut near the middle (`r2a`), even when `w` is odd.
  The junction is at the right end, of the colour opposite to `a`.
* Rule 2b, otherwise: a vertical cut after `cs2b` columns. The left strip
  holds two paths, `a` to a junction at its bottom right and a junction at
  its top right to `b`; the rest holds one path between the two partner
  junctions. The strip is a leaf (stored pair of paths) when both its sides
  are at most 11, otherwise it is cut horizontally in the middle.
-/

namespace StGilbert


/-! ## Gluing helpers -/

theorem Cover.path {B : Box} {a b : Cell} {P : List Cell} (h : Cover B [(a, b)] [P]) :
    IsPathFT P a b :=
  (List.forall₂_cons.1 h.1).1

theorem glue2 {B lo hi : Box} {a u v b : Cell} {P Q : List Cell}
    (hlo : Cover lo [(a, u)] [P]) (hhi : Cover hi [(v, b)] [Q])
    (hpart : ∀ p, B.mem p ↔ lo.mem p ∨ hi.mem p) (hdisj : ∀ p, lo.mem p → ¬ hi.mem p)
    (huv : Adj u v) : Cover B [(a, b)] [P ++ Q] := by
  refine Cover.glue hlo hhi hpart hdisj ?_
    (List.Forall₂.cons (hlo.path.append hhi.path huv) List.Forall₂.nil)
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
  exact List.Perm.refl _

theorem glueStrip {S lo hi : Box} {a p1 p2 b : Cell} {PL PH : List Cell}
    (hlo : Cover lo [(a, p1)] [PL]) (hhi : Cover hi [(p2, b)] [PH])
    (hpart : ∀ p, S.mem p ↔ lo.mem p ∨ hi.mem p) (hdisj : ∀ p, lo.mem p → ¬ hi.mem p) :
    Cover S [(a, p1), (p2, b)] [PL, PH] := by
  refine Cover.glue hlo hhi hpart hdisj ?_
    (List.Forall₂.cons hlo.path (List.Forall₂.cons hhi.path List.Forall₂.nil))
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
  exact List.Perm.refl _

theorem glue3 {B S R : Box} {a p1 q1 q2 p2 b : Cell} {P1 P2 Q : List Cell}
    (hs : Cover S [(a, p1), (p2, b)] [P1, P2]) (hr : Cover R [(q1, q2)] [Q])
    (hpart : ∀ p, B.mem p ↔ S.mem p ∨ R.mem p) (hdisj : ∀ p, S.mem p → ¬ R.mem p)
    (h1 : Adj p1 q1) (h2 : Adj q2 p2) : Cover B [(a, b)] [P1 ++ Q ++ P2] := by
  have hP1 : IsPathFT P1 a p1 := (List.forall₂_cons.1 hs.1).1
  have hP2 : IsPathFT P2 p2 b := (List.forall₂_cons.1 (List.forall₂_cons.1 hs.1).2).1
  refine Cover.glue hs hr hpart hdisj ?_
    (List.Forall₂.cons ((hP1.append hr.path h1).append hP2 h2) List.Forall₂.nil)
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
  exact List.Perm.append_left P1 List.perm_append_comm

theorem lox_hix_part {B : Box} {c : ℕ} (hc : c ≤ B.w) (p : Cell) :
    B.mem p ↔ (B.lox c).mem p ∨ (B.hix c).mem p := by
  simp only [Box.mem, Box.lox, Box.hix]; omega

theorem lox_hix_disj (B : Box) (c : ℕ) (p : Cell) : (B.lox c).mem p → ¬ (B.hix c).mem p := by
  simp only [Box.mem, Box.lox, Box.hix]; omega

theorem loy_hiy_part {B : Box} {c : ℕ} (hc : c ≤ B.h) (p : Cell) :
    B.mem p ↔ (B.loy c).mem p ∨ (B.hiy c).mem p := by
  simp only [Box.mem, Box.loy, Box.hiy]; omega

theorem loy_hiy_disj (B : Box) (c : ℕ) (p : Cell) : (B.loy c).mem p → ¬ (B.hiy c).mem p := by
  simp only [Box.mem, Box.loy, Box.hiy]; omega

theorem flipK_spec (q p : Cell) :
    flipK q p ≤ 1 ∧ (q.1 + q.2 + flipK q p) % 2 ≠ (p.1 + p.2) % 2 := by
  unfold flipK col; split_ifs with h <;> omega

/-! ## Leaves on any box -/

/-- Coordinates relative to the corner of `B`. -/
def toO (B : Box) (p : Cell) : Cell := (p.1 - B.x0, p.2 - B.y0)

theorem tr_toO {B : Box} {p : Cell} (hp : B.mem p) : tr (B.x0, B.y0) (toO B p) = p := by
  unfold tr toO Box.mem at *; exact Prod.ext (by simp only; omega) (by simp only; omega)

/-- The stored leaf path, moved to `B`. -/
def leafPath (B : Box) (a b : Cell) : List Cell :=
  (leafPath1 B.w B.h (toO B a) (toO B b)).map (tr (B.x0, B.y0))

theorem leaf_cover {B : Box} {a b : Cell} (hinv : Inv1 B a b) (hhw : B.h ≤ B.w)
    (hw : B.w ≤ 11) : Cover B [(a, b)] [leafPath B a b] := by
  have h1 := (leaf1_cover hinv.toOrigin hhw hw).translate (B.x0, B.y0)
  obtain ⟨-, -, -, -, -, ⟨ha, -⟩, ⟨hb, -⟩⟩ := hinv
  simp only [List.map_cons, List.map_nil] at h1
  have e1 : tr (B.x0, B.y0) (a.1 - B.x0, a.2 - B.y0) = a := tr_toO ha
  have e2 : tr (B.x0, B.y0) (b.1 - B.x0, b.2 - B.y0) = b := tr_toO hb
  rw [e1, e2] at h1
  exact h1

/-! ## Rule parameters -/

/-- Rule 1 cut: the middle of the long side, made even when `h` is odd. -/
def cut1 (w h : ℕ) : ℕ := if h % 2 = 1 ∧ (w / 2) % 2 = 1 then w / 2 - 1 else w / 2

theorem cut1_spec (w h : ℕ) :
    (cut1 w h = w / 2 ∨ cut1 w h + 1 = w / 2) ∧ (h % 2 = 1 → cut1 w h % 2 = 0) := by
  unfold cut1; split_ifs <;> omega

/-- Rule 2a cut: the middle of the short side, made even when `w` is odd. -/
def r2a (w h : ℕ) : ℕ := if w % 2 = 1 ∧ (h / 2) % 2 = 1 then h / 2 - 1 else h / 2

theorem r2a_spec (w h : ℕ) :
    (r2a w h = h / 2 ∨ r2a w h + 1 = h / 2) ∧ (w % 2 = 1 → r2a w h % 2 = 0) := by
  unfold r2a; split_ifs <;> omega

/-- Rule 2a applies: both halves have sides at least 4 and aspect at most 3. -/
def Ok2a (w h : ℕ) : Prop :=
  4 ≤ r2a w h ∧ 4 ≤ h - r2a w h ∧ w ≤ 3 * r2a w h ∧ w ≤ 3 * (h - r2a w h)

instance (w h : ℕ) : Decidable (Ok2a w h) := by unfold Ok2a; infer_instance

/-- Rule 2b strip width: the largest even number at most `w / 2` and at most
`3 * (h / 2)`. -/
def cs2b (w h : ℕ) : ℕ :=
  if (min (w / 2) (3 * (h / 2))) % 2 = 0 then min (w / 2) (3 * (h / 2))
  else min (w / 2) (3 * (h / 2)) - 1

theorem cs2b_spec (w h : ℕ) :
    cs2b w h % 2 = 0 ∧ cs2b w h ≤ w / 2 ∧ cs2b w h ≤ 3 * (h / 2) ∧
      (w / 2 ≤ cs2b w h + 1 ∨ 3 * (h / 2) ≤ cs2b w h + 1) := by
  unfold cs2b; simp only [Nat.min_def]; split_ifs <;> omega

/-- Rule 3 (Hilbert Kind-3 U-turn) horizontal cut: largest even number at most
`h / 2`. -/
def r3h (h : ℕ) : ℕ := if (h / 2) % 2 = 0 then h / 2 else h / 2 - 1

theorem r3h_spec (h : ℕ) :
    r3h h % 2 = 0 ∧ r3h h ≤ h / 2 ∧ h / 2 ≤ r3h h + 1 := by
  unfold r3h; split_ifs <;> omega

/-! ## Junction cells -/

/-- Rule 3, bottom-left side of junction 1. -/
def h3j1u (B : Box) (a : Cell) : Cell :=
  (B.x0 + flipK (B.x0, B.y0 + r3h B.h - 1) a, B.y0 + r3h B.h - 1)

/-- Rule 3, top side of junction 1. -/
def h3j1v (B : Box) (a : Cell) : Cell := ((h3j1u B a).1, B.y0 + r3h B.h)

/-- Rule 3, bottom-right side of junction 2. -/
def h3j2u (B : Box) (b : Cell) : Cell :=
  (B.x0 + B.w - 1 - flipK (B.x0 + B.w - 1, B.y0 + r3h B.h - 1) b, B.y0 + r3h B.h - 1)

/-- Rule 3, top side of junction 2. -/
def h3j2v (B : Box) (b : Cell) : Cell := ((h3j2u B b).1, B.y0 + r3h B.h)

/-- Rule 1, left side of the junction. -/
def j1u (B : Box) (a : Cell) : Cell :=
  (B.x0 + cut1 B.w B.h - 1, B.y0 + flipK (B.x0 + cut1 B.w B.h - 1, B.y0) a)

/-- Rule 1, right side of the junction. -/
def j1v (B : Box) (a : Cell) : Cell := (B.x0 + cut1 B.w B.h, (j1u B a).2)

/-- Rule 2a, lower side of the junction. -/
def j2u (B : Box) (a : Cell) : Cell :=
  (B.x0 + B.w - 1 - flipK (B.x0 + B.w - 1, B.y0 + r2a B.w B.h - 1) a, B.y0 + r2a B.w B.h - 1)

/-- Rule 2a, upper side of the junction. -/
def j2v (B : Box) (a : Cell) : Cell := ((j2u B a).1, B.y0 + r2a B.w B.h)

/-- Rule 2b, strip side of the junction of path one. -/
def ujS1 (B : Box) (a : Cell) : Cell :=
  (B.x0 + cs2b B.w B.h - 1, B.y0 + flipK (B.x0 + cs2b B.w B.h - 1, B.y0) a)

/-- Rule 2b, rest side of the junction of path one. -/
def ujR1 (B : Box) (a : Cell) : Cell := (B.x0 + cs2b B.w B.h, (ujS1 B a).2)

/-- Rule 2b, strip side of the junction of path two. -/
def ujS2 (B : Box) (b : Cell) : Cell :=
  (B.x0 + cs2b B.w B.h - 1,
   B.y0 + B.h - 1 - flipK (B.x0 + cs2b B.w B.h - 1, B.y0 + B.h - 1) b)

/-- Rule 2b, rest side of the junction of path two. -/
def ujR2 (B : Box) (b : Cell) : Cell := (B.x0 + cs2b B.w B.h, (ujS2 B b).2)

/-- Rule 2b, stored strip path `i` (0 or 1), moved to `B`. -/
def sPath (B : Box) (a b : Cell) (i : ℕ) : List Cell :=
  ((stripPaths0 (cs2b B.w B.h) B.h (toO B a) (toO B b)).map
    (List.map (tr (B.x0, B.y0)))).getD i []

/-! ## The construction -/

section
variable (go : Box → Cell → Cell → List Cell)

def case1 (B : Box) (a b : Cell) : List Cell :=
  go (B.lox (cut1 B.w B.h)) a (j1u B a) ++ go (B.hix (cut1 B.w B.h)) (j1v B a) b

def case2a (B : Box) (a b : Cell) : List Cell :=
  go (B.loy (r2a B.w B.h)) a (j2u B a) ++ go (B.hiy (r2a B.w B.h)) (j2v B a) b

def case2b (B : Box) (a b : Cell) : List Cell :=
  if cs2b B.w B.h ≤ 11 ∧ B.h ≤ 11 then
    sPath B a b 0 ++ go (B.hix (cs2b B.w B.h)) (ujR1 B a) (ujR2 B b) ++ sPath B a b 1
  else
    go ((B.lox (cs2b B.w B.h)).loy (B.h / 2)) a (ujS1 B a) ++
      go (B.hix (cs2b B.w B.h)) (ujR1 B a) (ujR2 B b) ++
      go ((B.lox (cs2b B.w B.h)).hiy (B.h / 2)) (ujS2 B b) b

/-- Rule 3 (Hilbert Kind-3 U-turn): bottom-left, top full-width, bottom-right. -/
def case3 (B : Box) (a b : Cell) : List Cell :=
  go ((B.loy (r3h B.h)).lox (B.w / 2)) a (h3j1u B a) ++
    go (B.hiy (r3h B.h)) (h3j1v B a) (h3j2v B b) ++
    go ((B.loy (r3h B.h)).hix (B.w / 2)) (h3j2u B b) b

/-- Rule 1 / Rule 3 dispatch when `a` is at the left and `b` is at the right. -/
def stepB (B : Box) (a b : Cell) : List Cell :=
  if a.2 ≤ B.y0 + 1 ∧ b.2 ≤ B.y0 + 1 ∧ 2 * B.w ≤ 3 * B.h then case3 go B a b
  else case1 go B a b

/-- One cut, with `a` at the left and, if both ends are at the left, `a` at the
bottom. -/
def stepF (B : Box) (a b : Cell) : List Cell :=
  if b.1 ≤ B.x0 + 1 then
    if 2 * B.w ≤ 3 * B.h then
      (case3 (fun B' a' b' => (go B'.T a'.swap b'.swap).map Prod.swap) B.T a.swap b.swap).map Prod.swap
    else if Ok2a B.w B.h then case2a go B a b else case2b go B a b
  else if B.y0 + B.h ≤ a.2 + 2 ∧ B.y0 + B.h ≤ b.2 + 2 then
    (stepB go B (B.reflY a) (B.reflY b)).map B.reflY
  else stepB go B a b

/-- `a` comes first in the rules: at the left, and at the bottom if both ends
are at the left. -/
def First (B : Box) (a b : Cell) : Prop := a.1 ≤ B.x0 + 1 ∧ (¬ b.1 ≤ B.x0 + 1 ∨ a.2 ≤ B.y0 + 1)

instance (B : Box) (a b : Cell) : Decidable (First B a b) := by unfold First; infer_instance

def stepS (B : Box) (a b : Cell) : List Cell :=
  if First B a b then stepF go B a b else (stepF go B b a).reverse

/-- A box with `h ≤ w`: a leaf, or one cut after mirroring if both ends are at
the right. -/
def core (B : Box) (a b : Cell) : List Cell :=
  if B.w ≤ 11 then leafPath B a b
  else if B.x0 + 1 < a.1 ∧ B.x0 + 1 < b.1 then (stepS go B (B.refl a) (B.refl b)).map B.refl
  else stepS go B a b

end

/-- The construction with recursion depth bounded by `n`. -/
def solve : ℕ → Box → Cell → Cell → List Cell
  | 0, _, a, _ => [a]
  | n + 1, B, a, b =>
    if B.h ≤ B.w then core (solve n) B a b
    else (core (solve n) B.T a.swap b.swap).map Prod.swap

/-- The st-path of a corner job. -/
def stPath (B : Box) (a b : Cell) : List Cell := solve (B.w + B.h) B a b

/-! ## Correctness of one cut -/

/-- `go` solves every corner job on a box smaller than `B` (in `w + h`). -/
def RecOK (go : Box → Cell → Cell → List Cell) (B : Box) : Prop :=
  ∀ B' a' b', Inv1 B' a' b' → B'.w + B'.h < B.w + B.h → Cover B' [(a', b')] [go B' a' b']

/-! ### Rule 1 -/

theorem c1_lo {x0 y0 w h c k : ℕ} {a : Cell} {ay : Bool}
    (hs : ShapeOK ⟨x0, y0, w, h⟩) (hhw : h ≤ w) (h12 : 12 ≤ w)
    (hc : (c = w / 2 ∨ c + 1 = w / 2) ∧ (h % 2 = 1 → c % 2 = 0))
    (hk : k ≤ 1 ∧ ((x0 + c - 1, y0).1 + (x0 + c - 1, y0).2 + k) % 2 ≠ (a.1 + a.2) % 2)
    (ha : NearC ⟨x0, y0, w, h⟩ (false, ay) a) :
    Inv1 ⟨x0, y0, c, h⟩ a (x0 + c - 1, y0 + k) := by
  obtain ⟨s1, s2, s3, s4⟩ := hs
  obtain ⟨⟨ha1, ha2, ha3, ha4⟩, had⟩ := ha
  obtain ⟨hc0, hce⟩ := hc
  obtain ⟨hk1, hk2⟩ := hk
  dsimp only at *
  simp only [Bool.cond_false] at had
  have hc5 : 5 ≤ c ∧ c ≤ w := by omega
  have hcomp : Compat ⟨x0, y0, c, h⟩ a (x0 + c - 1, y0 + k) := by
    clear * - hce hk1 hk2 hc5
    refine ⟨fun hodd => ?_, fun _ => ?_⟩
    · have := hce hodd.2; dsimp only at hodd; omega
    · simp only [col]; omega
  clear hk2 hce
  refine ⟨⟨?_, ?_, ?_, ?_⟩, hcomp, (false, ay), (true, false), by simp, ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩,
    ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩⟩ <;> simp only [Bool.cond_false, Bool.cond_true] <;> omega

theorem c1_hi {x0 y0 w h c k : ℕ} {a b : Cell} {by' : Bool}
    (hs : ShapeOK ⟨x0, y0, w, h⟩) (hhw : h ≤ w) (h12 : 12 ≤ w)
    (hc : (c = w / 2 ∨ c + 1 = w / 2) ∧ (h % 2 = 1 → c % 2 = 0))
    (hk : k ≤ 1 ∧ ((x0 + c - 1, y0).1 + (x0 + c - 1, y0).2 + k) % 2 ≠ (a.1 + a.2) % 2)
    (hab : Compat ⟨x0, y0, w, h⟩ a b) (hb : NearC ⟨x0, y0, w, h⟩ (true, by') b) :
    Inv1 ⟨x0 + c, y0, w - c, h⟩ (x0 + c, y0 + k) b := by
  obtain ⟨s1, s2, s3, s4⟩ := hs
  obtain ⟨⟨hb1, hb2, hb3, hb4⟩, hbd⟩ := hb
  obtain ⟨hc0, hce⟩ := hc
  obtain ⟨hk1, hk2⟩ := hk
  obtain ⟨hp1, hp2⟩ := hab
  dsimp only at *
  simp only [Bool.cond_true] at hbd
  have hc5 : 5 ≤ c ∧ c ≤ w := by omega
  have hcomp : Compat ⟨x0 + c, y0, w - c, h⟩ (x0 + c, y0 + k) b := by
    clear * - hce hk1 hk2 hc5 hp1 hp2
    refine ⟨fun hodd => ?_, fun hev => ?_⟩
    · dsimp only at hodd
      have hce' := hce hodd.2
      have := hp1 (by omega)
      clear hp1 hp2 hce
      simp only [col] at this ⊢; omega
    · dsimp only at hev
      have := hp2 (by
        intro hodd; apply hev; have := hce hodd.2; omega)
      clear hp1 hp2
      simp only [col] at this ⊢; omega
  clear hk2 hp1 hp2 hce
  refine ⟨⟨?_, ?_, ?_, ?_⟩, hcomp, (false, false), (true, by'), by simp, ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩,
    ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩⟩ <;> simp only [Bool.cond_false, Bool.cond_true] <;> omega

theorem case1_cover {go : Box → Cell → Cell → List Cell} {B : Box} {a b : Cell} {ay by' : Bool}
    (hrec : RecOK go B) (hs : ShapeOK B) (hhw : B.h ≤ B.w) (h12 : 12 ≤ B.w)
    (hc : Compat B a b) (ha : NearC B (false, ay) a) (hb : NearC B (true, by') b) :
    Cover B [(a, b)] [case1 go B a b] := by
  obtain ⟨x0, y0, w, h⟩ := B
  dsimp only at hhw h12
  unfold case1 j1v j1u
  dsimp only
  have hcs := (cut1_spec w h).1
  refine glue2 (hrec _ _ _ (c1_lo hs hhw h12 (cut1_spec w h) (flipK_spec _ a) ha) ?_)
    (hrec _ _ _ (c1_hi hs hhw h12 (cut1_spec w h) (flipK_spec _ a) hc hb) ?_)
    (lox_hix_part ?_) (lox_hix_disj _ _) ?_ <;>
  dsimp only [Box.lox, Box.hix, Adj] <;> omega

/-! ### Rule 2a -/

theorem c2a_lo {x0 y0 w h r k : ℕ} {a : Cell}
    (hs : ShapeOK ⟨x0, y0, w, h⟩) (hhw : h ≤ w) (h12 : 12 ≤ w)
    (hr : (r = h / 2 ∨ r + 1 = h / 2) ∧ (w % 2 = 1 → r % 2 = 0))
    (hok : 4 ≤ r ∧ 4 ≤ h - r ∧ w ≤ 3 * r ∧ w ≤ 3 * (h - r))
    (hk : k ≤ 1 ∧
      ((x0 + w - 1, y0 + r - 1).1 + (x0 + w - 1, y0 + r - 1).2 + k) % 2 ≠ (a.1 + a.2) % 2)
    (ha : NearC ⟨x0, y0, w, h⟩ (false, false) a) :
    Inv1 ⟨x0, y0, w, r⟩ a (x0 + w - 1 - k, y0 + r - 1) := by
  obtain ⟨s1, s2, s3, s4⟩ := hs
  obtain ⟨⟨ha1, ha2, ha3, ha4⟩, had⟩ := ha
  obtain ⟨hr0, hre⟩ := hr
  obtain ⟨o1, o2, o3, o4⟩ := hok
  obtain ⟨hk1, hk2⟩ := hk
  dsimp only at *
  simp only [Bool.cond_false] at had
  have hcomp : Compat ⟨x0, y0, w, r⟩ a (x0 + w - 1 - k, y0 + r - 1) := by
    clear * - hre hk1 hk2 o1 h12
    refine ⟨fun hodd => ?_, fun _ => ?_⟩
    · have := hre hodd.1; dsimp only at hodd; omega
    · simp only [col]; omega
  clear hk2 hre
  refine ⟨⟨?_, ?_, ?_, ?_⟩, hcomp, (false, false), (true, true), by decide, ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩,
    ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩⟩ <;> simp only [Bool.cond_false, Bool.cond_true] <;> omega

theorem c2a_hi {x0 y0 w h r k : ℕ} {a b : Cell}
    (hs : ShapeOK ⟨x0, y0, w, h⟩) (hhw : h ≤ w) (h12 : 12 ≤ w)
    (hr : (r = h / 2 ∨ r + 1 = h / 2) ∧ (w % 2 = 1 → r % 2 = 0))
    (hok : 4 ≤ r ∧ 4 ≤ h - r ∧ w ≤ 3 * r ∧ w ≤ 3 * (h - r))
    (hk : k ≤ 1 ∧
      ((x0 + w - 1, y0 + r - 1).1 + (x0 + w - 1, y0 + r - 1).2 + k) % 2 ≠ (a.1 + a.2) % 2)
    (hab : Compat ⟨x0, y0, w, h⟩ a b) (hb : NearC ⟨x0, y0, w, h⟩ (false, true) b) :
    Inv1 ⟨x0, y0 + r, w, h - r⟩ (x0 + w - 1 - k, y0 + r) b := by
  obtain ⟨s1, s2, s3, s4⟩ := hs
  obtain ⟨⟨hb1, hb2, hb3, hb4⟩, hbd⟩ := hb
  obtain ⟨hr0, hre⟩ := hr
  obtain ⟨o1, o2, o3, o4⟩ := hok
  obtain ⟨hk1, hk2⟩ := hk
  obtain ⟨hp1, hp2⟩ := hab
  dsimp only at *
  simp only [Bool.cond_false, Bool.cond_true] at hbd
  have hrh : r ≤ h := by omega
  have hcomp : Compat ⟨x0, y0 + r, w, h - r⟩ (x0 + w - 1 - k, y0 + r) b := by
    clear * - hre hk1 hk2 o1 hrh h12 hp1 hp2
    refine ⟨fun hodd => ?_, fun hev => ?_⟩
    · dsimp only at hodd
      have hre' := hre hodd.1
      have := hp1 (by omega)
      clear hp1 hp2 hre
      simp only [col] at this ⊢; omega
    · dsimp only at hev
      have := hp2 (by
        intro hodd; apply hev; have := hre hodd.1; omega)
      clear hp1 hp2
      simp only [col] at this ⊢; omega
  clear hk2 hp1 hp2 hre
  refine ⟨⟨?_, ?_, ?_, ?_⟩, hcomp, (true, false), (false, true), by decide, ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩,
    ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩⟩ <;> simp only [Bool.cond_false, Bool.cond_true] <;> omega

theorem case2a_cover {go : Box → Cell → Cell → List Cell} {B : Box} {a b : Cell}
    (hrec : RecOK go B) (hs : ShapeOK B) (hhw : B.h ≤ B.w) (h12 : 12 ≤ B.w) (hok : Ok2a B.w B.h)
    (hc : Compat B a b) (ha : NearC B (false, false) a) (hb : NearC B (false, true) b) :
    Cover B [(a, b)] [case2a go B a b] := by
  obtain ⟨x0, y0, w, h⟩ := B
  dsimp only at hhw h12 hok
  have hok' := hok
  unfold Ok2a at hok'
  unfold case2a j2v j2u
  dsimp only
  have hr := (r2a_spec w h).1
  refine glue2 (hrec _ _ _ (c2a_lo hs hhw h12 (r2a_spec w h) hok (flipK_spec _ a) ha) ?_)
    (hrec _ _ _ (c2a_hi hs hhw h12 (r2a_spec w h) hok (flipK_spec _ a) hc hb) ?_)
    (loy_hiy_part ?_) (loy_hiy_disj _ _) ?_ <;>
  dsimp only [Box.loy, Box.hiy, Adj] <;> omega

/-! ### Rule 2b -/

theorem c2b_rest {x0 y0 w h cs k1 k2 : ℕ} {a b : Cell}
    (hs : ShapeOK ⟨x0, y0, w, h⟩) (hhw : h ≤ w) (h12 : 12 ≤ w)
    (hcs : cs % 2 = 0 ∧ cs ≤ w / 2 ∧ cs ≤ 3 * (h / 2) ∧
      (w / 2 ≤ cs + 1 ∨ 3 * (h / 2) ≤ cs + 1))
    (hk1 : k1 ≤ 1 ∧ ((x0 + cs - 1, y0).1 + (x0 + cs - 1, y0).2 + k1) % 2 ≠ (a.1 + a.2) % 2)
    (hk2 : k2 ≤ 1 ∧ ((x0 + cs - 1, y0 + h - 1).1 + (x0 + cs - 1, y0 + h - 1).2 + k2) % 2 ≠
      (b.1 + b.2) % 2)
    (hab : Compat ⟨x0, y0, w, h⟩ a b) :
    Inv1 ⟨x0 + cs, y0, w - cs, h⟩ (x0 + cs, y0 + k1) (x0 + cs, y0 + h - 1 - k2) := by
  obtain ⟨s1, s2, s3, s4⟩ := hs
  obtain ⟨c1, c2, c3, c4⟩ := hcs
  obtain ⟨hk1, hk1'⟩ := hk1
  obtain ⟨hk2, hk2'⟩ := hk2
  obtain ⟨hp1, hp2⟩ := hab
  dsimp only at *
  have hcs6 : 6 ≤ cs ∧ cs ≤ w := by omega
  have hcomp : Compat ⟨x0 + cs, y0, w - cs, h⟩ (x0 + cs, y0 + k1) (x0 + cs, y0 + h - 1 - k2) := by
    clear * - c1 hk1 hk1' hk2 hk2' hp1 hp2 hcs6 s2
    refine ⟨fun hodd => ?_, fun hev => ?_⟩
    · dsimp only at hodd
      have := hp1 (by omega)
      clear hp1 hp2
      simp only [col] at this ⊢; omega
    · dsimp only at hev
      have := hp2 (by omega)
      clear hp1 hp2
      simp only [col] at this ⊢; omega
  clear hk1' hk2' hp1 hp2
  refine ⟨⟨?_, ?_, ?_, ?_⟩, hcomp, (false, false), (false, true), by decide, ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩,
    ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩⟩ <;> simp only [Bool.cond_false, Bool.cond_true] <;> omega

theorem c2b_lo {x0 y0 w h cs k1 : ℕ} {a : Cell}
    (hs : ShapeOK ⟨x0, y0, w, h⟩) (hhw : h ≤ w) (h12 : 12 ≤ w)
    (hcs : cs % 2 = 0 ∧ cs ≤ w / 2 ∧ cs ≤ 3 * (h / 2) ∧
      (w / 2 ≤ cs + 1 ∨ 3 * (h / 2) ≤ cs + 1))
    (hnl : ¬ (cs ≤ 11 ∧ h ≤ 11))
    (hk1 : k1 ≤ 1 ∧ ((x0 + cs - 1, y0).1 + (x0 + cs - 1, y0).2 + k1) % 2 ≠ (a.1 + a.2) % 2)
    (ha : NearC ⟨x0, y0, w, h⟩ (false, false) a) :
    Inv1 ⟨x0, y0, cs, h / 2⟩ a (x0 + cs - 1, y0 + k1) := by
  obtain ⟨s1, s2, s3, s4⟩ := hs
  obtain ⟨c1, c2, c3, c4⟩ := hcs
  obtain ⟨hk1, hk1'⟩ := hk1
  obtain ⟨⟨ha1, ha2, ha3, ha4⟩, had⟩ := ha
  dsimp only at *
  simp only [Bool.cond_false] at had
  have hcs6 : 6 ≤ cs := by omega
  have hcomp : Compat ⟨x0, y0, cs, h / 2⟩ a (x0 + cs - 1, y0 + k1) := by
    clear * - c1 hk1 hk1' hcs6
    refine ⟨fun hodd => ?_, fun _ => ?_⟩
    · dsimp only at hodd; omega
    · simp only [col]; omega
  clear hk1'
  refine ⟨⟨?_, ?_, ?_, ?_⟩, hcomp, (false, false), (true, false), by decide, ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩,
    ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩⟩ <;> simp only [Bool.cond_false, Bool.cond_true] <;> omega

theorem c2b_hi {x0 y0 w h cs k2 : ℕ} {b : Cell}
    (hs : ShapeOK ⟨x0, y0, w, h⟩) (hhw : h ≤ w) (h12 : 12 ≤ w)
    (hcs : cs % 2 = 0 ∧ cs ≤ w / 2 ∧ cs ≤ 3 * (h / 2) ∧
      (w / 2 ≤ cs + 1 ∨ 3 * (h / 2) ≤ cs + 1))
    (hnl : ¬ (cs ≤ 11 ∧ h ≤ 11))
    (hk2 : k2 ≤ 1 ∧ ((x0 + cs - 1, y0 + h - 1).1 + (x0 + cs - 1, y0 + h - 1).2 + k2) % 2 ≠
      (b.1 + b.2) % 2)
    (hb : NearC ⟨x0, y0, w, h⟩ (false, true) b) :
    Inv1 ⟨x0, y0 + h / 2, cs, h - h / 2⟩ (x0 + cs - 1, y0 + h - 1 - k2) b := by
  obtain ⟨s1, s2, s3, s4⟩ := hs
  obtain ⟨c1, c2, c3, c4⟩ := hcs
  obtain ⟨hk2, hk2'⟩ := hk2
  obtain ⟨⟨hb1, hb2, hb3, hb4⟩, hbd⟩ := hb
  dsimp only at *
  simp only [Bool.cond_false, Bool.cond_true] at hbd
  have hcs6 : 6 ≤ cs := by omega
  have hcomp : Compat ⟨x0, y0 + h / 2, cs, h - h / 2⟩ (x0 + cs - 1, y0 + h - 1 - k2) b := by
    clear * - c1 hk2 hk2' hcs6 s2
    refine ⟨fun hodd => ?_, fun _ => ?_⟩
    · dsimp only at hodd; omega
    · simp only [col]; omega
  clear hk2'
  refine ⟨⟨?_, ?_, ?_, ?_⟩, hcomp, (true, true), (false, true), by decide, ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩,
    ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩⟩ <;> simp only [Bool.cond_false, Bool.cond_true] <;> omega

theorem flipK_rel {q q' p : Cell} {x0 y0 : ℕ} (h1 : q.1 = q'.1 + x0) (h2 : q.2 = q'.2 + y0)
    (hx : x0 ≤ p.1) (hy : y0 ≤ p.2) : flipK q' (p.1 - x0, p.2 - y0) = flipK q p := by
  unfold flipK col; dsimp only; split_ifs <;> omega

theorem c2b_leaf {x0 y0 w h cs : ℕ} {a b : Cell}
    (hs : ShapeOK ⟨x0, y0, w, h⟩) (h12 : 12 ≤ w)
    (hcs : cs % 2 = 0 ∧ cs ≤ w / 2 ∧ cs ≤ 3 * (h / 2) ∧
      (w / 2 ≤ cs + 1 ∨ 3 * (h / 2) ≤ cs + 1))
    (hl : cs ≤ 11 ∧ h ≤ 11) (hab : Compat ⟨x0, y0, w, h⟩ a b)
    (ha : NearC ⟨x0, y0, w, h⟩ (false, false) a) (hb : NearC ⟨x0, y0, w, h⟩ (false, true) b) :
    Cover ⟨x0, y0, cs, h⟩
      [(a, (x0 + cs - 1, y0 + flipK (x0 + cs - 1, y0) a)),
       ((x0 + cs - 1, y0 + h - 1 - flipK (x0 + cs - 1, y0 + h - 1) b), b)]
      ((stripPaths0 cs h (toO ⟨x0, y0, w, h⟩ a) (toO ⟨x0, y0, w, h⟩ b)).map
        (List.map (tr (x0, y0)))) := by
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
  have hT := (leaf2_cover c1 (by omega) (by omega) s2 hl.2 nA nB sc).translate (x0, y0)
  have e1 : flipK (cs - 1, 0) (a.1 - x0, a.2 - y0) = flipK (x0 + cs - 1, y0) a :=
    flipK_rel (by dsimp only; omega) (by dsimp only; omega) ha1 ha3
  have e2 : flipK (cs - 1, h - 1) (b.1 - x0, b.2 - y0) = flipK (x0 + cs - 1, y0 + h - 1) b :=
    flipK_rel (by dsimp only; omega) (by dsimp only; omega) hb1 hb3
  clear had hbd nA nB sc c2 c3 c4 s1 s3 s4 h12 hl
  have hJ : ([(toO ⟨x0, y0, w, h⟩ a, sj1 cs (toO ⟨x0, y0, w, h⟩ a)),
      (sj2 cs h (toO ⟨x0, y0, w, h⟩ b), toO ⟨x0, y0, w, h⟩ b)].map
        (fun e => (tr (x0, y0) e.1, tr (x0, y0) e.2))) =
      [(a, (x0 + cs - 1, y0 + flipK (x0 + cs - 1, y0) a)),
       ((x0 + cs - 1, y0 + h - 1 - flipK (x0 + cs - 1, y0 + h - 1) b), b)] := by
    simp only [List.map_cons, List.map_nil, toO, sj1, sj2, tr, e1, e2]
    have hf1 := (flipK_spec (x0 + cs - 1, y0 + h - 1) b).1
    clear * - hf1 hcs6 s2 ha1 ha3 hb1 hb3
    refine congrArg₂ _ (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_))
      (congrArg₂ _ (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)) rfl) <;> dsimp only <;> omega
  rw [hJ] at hT
  exact hT

theorem case2b_cover {go : Box → Cell → Cell → List Cell} {B : Box} {a b : Cell}
    (hrec : RecOK go B) (hs : ShapeOK B) (hhw : B.h ≤ B.w) (h12 : 12 ≤ B.w)
    (hc : Compat B a b) (ha : NearC B (false, false) a) (hb : NearC B (false, true) b) :
    Cover B [(a, b)] [case2b go B a b] := by
  obtain ⟨x0, y0, w, h⟩ := B
  dsimp only at hhw h12
  have hcs := cs2b_spec w h
  have s2 : 4 ≤ h := hs.2.1
  unfold case2b
  dsimp only
  split_ifs with hl
  · have hL : Cover ((⟨x0, y0, w, h⟩ : Box).lox (cs2b w h))
        [(a, ujS1 ⟨x0, y0, w, h⟩ a), (ujS2 ⟨x0, y0, w, h⟩ b, b)]
        [sPath ⟨x0, y0, w, h⟩ a b 0, sPath ⟨x0, y0, w, h⟩ a b 1] :=
      c2b_leaf hs h12 hcs hl hc ha hb
    unfold ujR1 ujR2
    refine glue3 hL
      (hrec _ _ _ (c2b_rest hs hhw h12 hcs (flipK_spec _ a) (flipK_spec _ b) hc) ?_)
      (lox_hix_part ?_) (lox_hix_disj _ _) ?_ ?_ <;>
    dsimp only [Box.lox, Box.hix, ujS1, ujS2, Adj] <;> omega
  · unfold ujR1 ujR2 ujS1 ujS2
    dsimp only
    refine glue3
      (glueStrip (hrec _ _ _ (c2b_lo hs hhw h12 hcs hl (flipK_spec _ a) ha) ?_)
        (hrec _ _ _ (c2b_hi hs hhw h12 hcs hl (flipK_spec _ b) hb) ?_)
        (loy_hiy_part ?_) (loy_hiy_disj _ _))
      (hrec _ _ _ (c2b_rest hs hhw h12 hcs (flipK_spec _ a) (flipK_spec _ b) hc) ?_)
      (lox_hix_part ?_) (lox_hix_disj _ _) ?_ ?_ <;>
    dsimp only [Box.lox, Box.hix, Box.loy, Box.hiy, Adj] <;> omega

/-! ### Rule 3 (Hilbert Kind-3 U-turn) -/

theorem c3_b1 {x0 y0 w h r k1 : ℕ} {a : Cell}
    (hw8 : 8 ≤ w) (hh8 : 8 ≤ h) (ha1 : 2 * w ≤ 3 * h) (ha2 : 2 * h ≤ 3 * w)
    (hr : r % 2 = 0 ∧ r ≤ h / 2 ∧ h / 2 ≤ r + 1)
    (hk1 : k1 ≤ 1 ∧ ((x0, y0 + r - 1).1 + (x0, y0 + r - 1).2 + k1) % 2 ≠ (a.1 + a.2) % 2)
    (ha : NearC ⟨x0, y0, w, h⟩ (false, false) a) :
    Inv1 ⟨x0, y0, w / 2, r⟩ a (x0 + k1, y0 + r - 1) := by
  obtain ⟨⟨ha1m, ha2m, ha3m, ha4m⟩, had⟩ := ha
  obtain ⟨hre, hr1, hr2⟩ := hr
  obtain ⟨hk1a, hk1b⟩ := hk1
  dsimp only at *
  simp only [Bool.cond_false] at had
  have hcomp : Compat ⟨x0, y0, w / 2, r⟩ a (x0 + k1, y0 + r - 1) := by
    clear * - hre hk1a hk1b hh8 hr1 hr2
    refine ⟨fun hodd => ?_, fun _ => ?_⟩
    · dsimp only at hodd; omega
    · simp only [col]; omega
  have hr4 : 4 ≤ r := by omega
  clear hk1b hre
  refine ⟨⟨?_, ?_, ?_, ?_⟩, hcomp, (false, false), (false, true), by decide,
    ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩, ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩⟩ <;>
  simp only [Bool.cond_false, Bool.cond_true] <;> omega

theorem c3_b2 {x0 y0 w h r k1 k2 : ℕ} {a b : Cell}
    (hw8 : 8 ≤ w) (hh8 : 8 ≤ h) (ha1 : 2 * w ≤ 3 * h) (ha2 : 2 * h ≤ 3 * w)
    (hr : r % 2 = 0 ∧ r ≤ h / 2 ∧ h / 2 ≤ r + 1)
    (hk1 : k1 ≤ 1 ∧ ((x0, y0 + r - 1).1 + (x0, y0 + r - 1).2 + k1) % 2 ≠ (a.1 + a.2) % 2)
    (hk2 : k2 ≤ 1 ∧ ((x0 + w - 1, y0 + r - 1).1 + (x0 + w - 1, y0 + r - 1).2 + k2) % 2 ≠
      (b.1 + b.2) % 2)
    (hab : Compat ⟨x0, y0, w, h⟩ a b) :
    Inv1 ⟨x0, y0 + r, w, h - r⟩ (x0 + k1, y0 + r) (x0 + w - 1 - k2, y0 + r) := by
  obtain ⟨hre, hr1, hr2⟩ := hr
  obtain ⟨hk1a, hk1b⟩ := hk1
  obtain ⟨hk2a, hk2b⟩ := hk2
  obtain ⟨hp1, hp2⟩ := hab
  dsimp only at *
  have hcomp : Compat ⟨x0, y0 + r, w, h - r⟩ (x0 + k1, y0 + r) (x0 + w - 1 - k2, y0 + r) := by
    clear * - hre hr1 hr2 hh8 hw8 hk1a hk1b hk2a hk2b hp1 hp2
    refine ⟨fun hodd => ?_, fun hev => ?_⟩
    · dsimp only at hodd
      have := hp1 (by omega)
      clear hp1 hp2
      simp only [col] at this ⊢; omega
    · dsimp only at hev
      have := hp2 (by omega)
      clear hp1 hp2
      simp only [col] at this ⊢; omega
  clear hk1b hk2b hp1 hp2 hre
  refine ⟨⟨?_, ?_, ?_, ?_⟩, hcomp, (false, false), (true, false), by decide,
    ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩, ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩⟩ <;>
  simp only [Bool.cond_false, Bool.cond_true] <;> omega

theorem c3_b3 {x0 y0 w h r k2 : ℕ} {b : Cell}
    (hw8 : 8 ≤ w) (hh8 : 8 ≤ h) (ha1 : 2 * w ≤ 3 * h) (ha2 : 2 * h ≤ 3 * w)
    (hr : r % 2 = 0 ∧ r ≤ h / 2 ∧ h / 2 ≤ r + 1)
    (hk2 : k2 ≤ 1 ∧ ((x0 + w - 1, y0 + r - 1).1 + (x0 + w - 1, y0 + r - 1).2 + k2) % 2 ≠
      (b.1 + b.2) % 2)
    (hb : NearC ⟨x0, y0, w, h⟩ (true, false) b) :
    Inv1 ⟨x0 + w / 2, y0, w - w / 2, r⟩ (x0 + w - 1 - k2, y0 + r - 1) b := by
  obtain ⟨⟨hb1m, hb2m, hb3m, hb4m⟩, hbd⟩ := hb
  obtain ⟨hre, hr1, hr2⟩ := hr
  obtain ⟨hk2a, hk2b⟩ := hk2
  dsimp only at *
  simp only [Bool.cond_false, Bool.cond_true] at hbd
  have hcomp : Compat ⟨x0 + w / 2, y0, w - w / 2, r⟩ (x0 + w - 1 - k2, y0 + r - 1) b := by
    clear * - hre hk2a hk2b hh8 hw8 hr1 hr2
    refine ⟨fun hodd => ?_, fun _ => ?_⟩
    · dsimp only at hodd; omega
    · simp only [col]; omega
  have hr4 : 4 ≤ r := by omega
  clear hk2b hre
  refine ⟨⟨?_, ?_, ?_, ?_⟩, hcomp, (true, true), (true, false), by decide,
    ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩, ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩⟩ <;>
  simp only [Bool.cond_false, Bool.cond_true] <;> omega

theorem case3_cover {go : Box → Cell → Cell → List Cell} {B : Box} {a b : Cell}
    (hrec : RecOK go B) (hw8 : 8 ≤ B.w) (hh8 : 8 ≤ B.h)
    (ha1 : 2 * B.w ≤ 3 * B.h) (ha2 : 2 * B.h ≤ 3 * B.w)
    (hc : Compat B a b) (ha : NearC B (false, false) a) (hb : NearC B (true, false) b) :
    Cover B [(a, b)] [case3 go B a b] := by
  obtain ⟨x0, y0, w, h⟩ := B
  dsimp only at hw8 hh8 ha1 ha2
  have hr := r3h_spec h
  unfold case3 h3j1v h3j2v h3j1u h3j2u
  dsimp only [Box.loy, Box.hiy, Box.lox, Box.hix]
  have h1 := c3_b1 hw8 hh8 ha1 ha2 hr (flipK_spec _ a) ha
  have h2 := c3_b2 hw8 hh8 ha1 ha2 hr (flipK_spec _ a) (flipK_spec _ b) hc
  have h3 := c3_b3 hw8 hh8 ha1 ha2 hr (flipK_spec _ b) hb
  have c1 := hrec _ _ _ h1 (by dsimp only; omega)
  have c2 := hrec _ _ _ h2 (by dsimp only; omega)
  have c3 := hrec _ _ _ h3 (by dsimp only; omega)
  have c13 : Cover ⟨x0, y0, w, r3h h⟩
      [(a, (x0 + flipK (x0, y0 + r3h h - 1) a, y0 + r3h h - 1)),
       ((x0 + w - 1 - flipK (x0 + w - 1, y0 + r3h h - 1) b, y0 + r3h h - 1), b)]
      [go ⟨x0, y0, w / 2, r3h h⟩ a (x0 + flipK (x0, y0 + r3h h - 1) a, y0 + r3h h - 1),
       go ⟨x0 + w / 2, y0, w - w / 2, r3h h⟩
         (x0 + w - 1 - flipK (x0 + w - 1, y0 + r3h h - 1) b, y0 + r3h h - 1) b] :=
    glueStrip c1 c3 (lox_hix_part (B := ⟨x0, y0, w, r3h h⟩) (c := w / 2) (by dsimp only; omega))
      (lox_hix_disj ⟨x0, y0, w, r3h h⟩ (w / 2))
  refine glue3 c13 c2 (loy_hiy_part (B := ⟨x0, y0, w, h⟩) (c := r3h h) (by dsimp only; omega))
    (loy_hiy_disj ⟨x0, y0, w, h⟩ (r3h h)) ?_ ?_ <;>
  dsimp only [Adj] <;> omega

/-! ## Dispatch -/

theorem stepB_cover {go : Box → Cell → Cell → List Cell} {B : Box} {a b : Cell}
    {ay by' : Bool} (hrec : RecOK go B) (hs : ShapeOK B) (hhw : B.h ≤ B.w) (h12 : 12 ≤ B.w)
    (hc : Compat B a b) (ha : NearC B (false, ay) a) (hb : NearC B (true, by') b) :
    Cover B [(a, b)] [stepB go B a b] := by
  have s2 := hs.2.1
  have had := ha.2
  have hbd := hb.2
  have ham := ha.1
  have hbm := hb.1
  unfold Box.mem at ham hbm
  unfold stepB
  split_ifs with h3
  · cases ay <;> cases by' <;> simp only [Bool.cond_false, Bool.cond_true] at had hbd <;>
    first
    | exact case3_cover hrec (by omega) (by omega) h3.2.2 (by omega) hc ha hb
    | omega
  · exact case1_cover hrec hs hhw h12 hc ha hb

theorem stepF_cover {go : Box → Cell → Cell → List Cell} {B : Box} {a b : Cell}
    (hrec : RecOK go B) (hinv : Inv1 B a b) (hhw : B.h ≤ B.w) (h12 : 12 ≤ B.w)
    (hf : First B a b) : Cover B [(a, b)] [stepF go B a b] := by
  obtain ⟨hs, hc, ⟨kax, kay⟩, ⟨kbx, kby⟩, hne, ha, hb⟩ := hinv
  have had := ha.2
  have hbd := hb.2
  have ham := ha.1
  have hbm := hb.1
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
       have c := (case3_cover hrecT (by simp only [Box.T]; omega) (by simp only [Box.T]; omega)
         (by simp only [Box.T]; omega) (by simp only [Box.T]; omega) hinvT.2.1 haT hbT).transpose
       simp only [List.map_cons, List.map_nil, Prod.swap_swap, Box.T_T] at c
       exact c)
  · cases kax <;> cases kay <;> cases kbx <;> cases kby <;>
    simp only [Bool.cond_false, Bool.cond_true] at had hbd <;>
    first
    | exact absurd rfl hne
    | exact case2a_cover hrec hs hhw h12 hok hc ha hb
    | omega
  · cases kax <;> cases kay <;> cases kbx <;> cases kby <;>
    simp only [Bool.cond_false, Bool.cond_true] at had hbd <;>
    first
    | exact absurd rfl hne
    | exact case2b_cover hrec hs hhw h12 hc ha hb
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
       have c := (stepB_cover hrec hs hhw h12 hinvY.2.1 haY hbY).mirrorY
       simp only [List.map_cons, List.map_nil, Box.reflY_reflY ha.1, Box.reflY_reflY hb.1] at c
       exact c)
  · cases kax <;> cases kbx <;> simp only [Bool.cond_false, Bool.cond_true] at had hbd <;>
    first
    | exact stepB_cover hrec hs hhw h12 hc ha hb
    | omega

theorem stepS_cover {go : Box → Cell → Cell → List Cell} {B : Box} {a b : Cell}
    (hrec : RecOK go B) (hinv : Inv1 B a b) (hhw : B.h ≤ B.w) (h12 : 12 ≤ B.w)
    (hnr : ¬ (B.x0 + 1 < a.1 ∧ B.x0 + 1 < b.1)) : Cover B [(a, b)] [stepS go B a b] := by
  unfold stepS
  split_ifs with hf
  · exact stepF_cover hrec hinv hhw h12 hf
  · refine (stepF_cover hrec hinv.symm hhw h12 ?_).reverse
    obtain ⟨hs, -, ⟨kax, kay⟩, ⟨kbx, kby⟩, hne, ⟨ham, had⟩, ⟨hbm, hbd⟩⟩ := hinv
    have s2 := hs.2.1
    unfold Box.mem at ham hbm
    unfold First at hf ⊢
    cases kax <;> cases kay <;> cases kbx <;> cases kby <;>
    simp only [Bool.cond_false, Bool.cond_true] at had hbd <;>
    first
    | exact absurd rfl hne
    | omega

theorem core_cover {go : Box → Cell → Cell → List Cell} {B : Box} {a b : Cell}
    (hrec : RecOK go B) (hinv : Inv1 B a b) (hhw : B.h ≤ B.w) :
    Cover B [(a, b)] [core go B a b] := by
  unfold core
  split_ifs with hw hr
  · exact leaf_cover hinv hhw hw
  · obtain ⟨-, -, ⟨kax, kay⟩, -, -, ⟨ham, had⟩, ⟨hbm, -⟩⟩ := id hinv
    have hnr : ¬ (B.x0 + 1 < (B.refl a).1 ∧ B.x0 + 1 < (B.refl b).1) := by
      have ham' := ham
      unfold Box.mem at ham'
      unfold Box.refl; dsimp only
      cases kax <;> simp only [Bool.cond_false, Bool.cond_true] at had <;> omega
    have h1 := (stepS_cover hrec hinv.mirror hhw (by omega) hnr).mirror
    simp only [List.map_cons, List.map_nil, Box.refl_refl ham, Box.refl_refl hbm] at h1
    exact h1
  · exact stepS_cover hrec hinv hhw (by omega) hr

/-! ## Main theorem -/

theorem solve_cover : ∀ (n : ℕ) (B : Box) (a b : Cell), Inv1 B a b → B.w + B.h ≤ n →
    Cover B [(a, b)] [solve n B a b]
  | 0, _, _, _, hinv, hn => by obtain ⟨⟨s1, -, -, -⟩, -⟩ := hinv; omega
  | n + 1, B, a, b, hinv, hn => by
    unfold solve
    split_ifs with hhw
    · exact core_cover (fun B' a' b' hi hlt => solve_cover n B' a' b' hi (by omega)) hinv hhw
    · have h1 := (core_cover (go := solve n) (B := B.T)
        (fun B' a' b' hi hlt => solve_cover n B' a' b' hi (by simp only [Box.T] at hlt; omega))
        hinv.transpose (by simp only [Box.T]; omega)).transpose
      simp only [List.map_cons, List.map_nil, Prod.swap_swap] at h1
      exact h1

/-- Correctness of the corner construction: for a box with both sides at
least 4 and aspect at most 3, and colour-compatible ends at or next to two
different corners, `stPath` is a path from `a` to `b` that visits every cell
of the box exactly once. -/
theorem stPath_cover {B : Box} {a b : Cell} (h : Inv1 B a b) :
    Cover B [(a, b)] [stPath B a b] :=
  solve_cover _ B a b h le_rfl

theorem stPath_hamiltonian {B : Box} {a b : Cell} (hshape : ShapeOK B) (hcol : Compat B a b)
    {ka kb : Bool × Bool} (hk : ka ≠ kb) (ha : NearC B ka a) (hb : NearC B kb b) :
    IsPathFT (stPath B a b) a b ∧ (stPath B a b).Nodup ∧
      ∀ p, p ∈ stPath B a b ↔ B.mem p := by
  have h := stPath_cover ⟨hshape, hcol, ka, kb, hk, ha, hb⟩
  refine ⟨h.path, ?_, ?_⟩
  · simpa using h.2.1
  · intro p; simpa using h.2.2 p

end StGilbert
