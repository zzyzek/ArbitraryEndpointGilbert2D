/-
SPDX-License-Identifier: CC0-1.0
Dedicated to the public domain under CC0 1.0 Universal.
-/
import StGilbert.CheckB
import StGilbert.Corner
import StGilbert.GLeafData
import StGilbert.WLeafData

/-!
# The general construction (arbitrary ends) and its soundness

`gG n B a b` searches for a path from `a` to `b` through every cell of `B`;
`gW n B s t p q` for two paths, one from `s` to a port and one from the other
port to `t`, covering `B` (`p`, `q` are the ports; the result says which port
`s` reaches). Both return `none` when the search fails. Rules:

* leaf: a stored path, checked with `coverB` at run time;
* one-path, separating cut: a cut with `a` on one side and `b` on the other,
  junction at position `k` along the cut line;
* one-path, U-turn: a strip at one end of an axis holds both ends and gets a
  two-path job with ports at positions `d1`, `M - 1 - d2` of the cut line,
  the rest gets a one-path job between the partner cells;
* two-path, split: a cut with `s`, its port on one side and the other port,
  `t` on the other;
* two-path, peel: the half `H` holding no free end gets a one-path job from
  its port to a junction, the other half a two-path job.

Main theorem: `gen_sound` (any returned path is a cover). Whether the search
always succeeds is a separate question (completeness).
-/

namespace StGilbert

/-! ## Cuts in either direction -/

/-- Length of `B` along axis `ax` (false: x, cut by a vertical line). -/
def Box.len (B : Box) (ax : Bool) : ℕ := if ax then B.h else B.w

/-- Length of the cut line of axis `ax`. -/
def Box.wid (B : Box) (ax : Bool) : ℕ := if ax then B.w else B.h

/-- Cell at position `k` of the cut line after `c`, on the low side. -/
def cutLo (B : Box) (ax : Bool) (c k : ℕ) : Cell :=
  if ax then (B.x0 + k, B.y0 + c - 1) else (B.x0 + c - 1, B.y0 + k)

/-- Cell at position `k` of the cut line after `c`, on the high side. -/
def cutHi (B : Box) (ax : Bool) (c k : ℕ) : Cell :=
  if ax then (B.x0 + k, B.y0 + c) else (B.x0 + c, B.y0 + k)

theorem cut_adj {B : Box} {ax : Bool} {c k : ℕ} (hc : 1 ≤ c) :
    Adj (cutLo B ax c k) (cutHi B ax c k) := by
  cases ax <;> simp [cutLo, cutHi, Adj] <;> omega

theorem cut_part {B : Box} {ax : Bool} {c : ℕ} (hc : c ≤ B.len ax) (p : Cell) :
    B.mem p ↔ (B.cut ax c).1.mem p ∨ (B.cut ax c).2.mem p :=
  Box.cut_mem (by cases ax <;> simpa [Box.len] using hc) p

theorem cut_part' {B : Box} {ax : Bool} {c : ℕ} (hc : c ≤ B.len ax) (p : Cell) :
    B.mem p ↔ (B.cut ax c).2.mem p ∨ (B.cut ax c).1.mem p := by
  rw [cut_part hc p, or_comm]

theorem cut_disj' (B : Box) (ax : Bool) (c : ℕ) (p : Cell) :
    (B.cut ax c).2.mem p → ¬ (B.cut ax c).1.mem p :=
  fun h1 h2 => Box.cut_disj B ax c p h2 h1

/-! ## Two-path results -/

/-- `(P1, P2, π1, π2)`: `P1` from `s` to `π1`, `P2` from `π2` to `t`. -/
abbrev WRes := List Cell × List Cell × Cell × Cell

/-- The two paths of `r` cover `B` and run between the stated ends. -/
def WCover (B : Box) (s t : Cell) (r : WRes) : Prop :=
  Cover B [(s, r.2.2.1), (r.2.2.2, t)] [r.1, r.2.1]

/-- Two one-path covers of the parts of a partition make a two-path cover. -/
theorem glueTwo {B lo hi : Box} {a b c d : Cell} {P Q : List Cell}
    (hlo : Cover lo [(a, b)] [P]) (hhi : Cover hi [(c, d)] [Q])
    (hpart : ∀ p, B.mem p ↔ lo.mem p ∨ hi.mem p) (hdisj : ∀ p, lo.mem p → ¬ hi.mem p) :
    Cover B [(a, b), (c, d)] [P, Q] :=
  glueStrip hlo hhi hpart hdisj

/-- A two-path cover of `N` and a one-path cover of `H`, the second path of
`N` continued backwards through `H`. -/
theorem gluePeel1 {B N H : Box} {s t x y u v : Cell} {Q1 Q2 PH : List Cell}
    (hN : Cover N [(s, x), (y, t)] [Q1, Q2]) (hH : Cover H [(u, v)] [PH])
    (hpart : ∀ p, B.mem p ↔ N.mem p ∨ H.mem p) (hdisj : ∀ p, N.mem p → ¬ H.mem p)
    (hvy : Adj v y) : Cover B [(s, x), (u, t)] [Q1, PH ++ Q2] := by
  have hQ1 : IsPathFT Q1 s x := (List.forall₂_cons.1 hN.1).1
  have hQ2 : IsPathFT Q2 y t := (List.forall₂_cons.1 (List.forall₂_cons.1 hN.1).2).1
  refine Cover.glue hN hH hpart hdisj ?_
    (List.Forall₂.cons hQ1 (List.Forall₂.cons (hH.path.append hQ2 hvy) List.Forall₂.nil))
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
  rw [List.append_assoc]
  exact List.Perm.append_left Q1 List.perm_append_comm

/-- A two-path cover of `N` and a one-path cover of `H`, the first path of
`N` continued through `H` backwards. -/
theorem gluePeel2 {B N H : Box} {s t x y u v : Cell} {Q1 Q2 PH : List Cell}
    (hN : Cover N [(s, x), (y, t)] [Q1, Q2]) (hH : Cover H [(u, v)] [PH])
    (hpart : ∀ p, B.mem p ↔ N.mem p ∨ H.mem p) (hdisj : ∀ p, N.mem p → ¬ H.mem p)
    (hxv : Adj x v) : Cover B [(s, u), (y, t)] [Q1 ++ PH.reverse, Q2] := by
  have hQ1 : IsPathFT Q1 s x := (List.forall₂_cons.1 hN.1).1
  have hQ2 : IsPathFT Q2 y t := (List.forall₂_cons.1 (List.forall₂_cons.1 hN.1).2).1
  have hHr := hH.reverse
  refine Cover.glue hN hHr hpart hdisj ?_
    (List.Forall₂.cons (hQ1.append hHr.path hxv) (List.Forall₂.cons hQ2 List.Forall₂.nil))
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
  exact List.Perm.append_left Q1 List.perm_append_comm

/-! ## Rules -/

section Rules
variable (go : Box → Cell → Cell → Option (List Cell))
  (goW : Box → Cell → Cell → Cell → Cell → Option WRes)

/-- Separating cut of axis `ax` after `c`, junction at position `k`. -/
def trySep (B : Box) (a b : Cell) (ax : Bool) (c k : ℕ) : Option (List Cell) :=
  if 1 ≤ c ∧ c ≤ B.len ax then
    if (B.cut ax c).1.mem a then
      (go (B.cut ax c).1 a (cutLo B ax c k)).bind fun P =>
        (go (B.cut ax c).2 (cutHi B ax c k) b).map fun Q => P ++ Q
    else
      (go (B.cut ax c).2 a (cutHi B ax c k)).bind fun P =>
        (go (B.cut ax c).1 (cutLo B ax c k) b).map fun Q => P ++ Q
  else none

/-- The strip and the rest of a U-turn, the strip at the low end (`fl` false)
or the high end of the axis. -/
def uStrip (B : Box) (ax fl : Bool) (c : ℕ) : Box := if fl then (B.cut ax c).2 else (B.cut ax c).1
def uRest (B : Box) (ax fl : Bool) (c : ℕ) : Box := if fl then (B.cut ax c).1 else (B.cut ax c).2
/-- Port cell in the strip and its partner in the rest, at position `k`. -/
def uPort (B : Box) (ax fl : Bool) (c k : ℕ) : Cell := if fl then cutHi B ax c k else cutLo B ax c k
def uPart (B : Box) (ax fl : Bool) (c k : ℕ) : Cell := if fl then cutLo B ax c k else cutHi B ax c k

/-- U-turn: strip of `uStrip`, ports at positions `d1` and `wid - 1 - d2`. -/
def tryU (B : Box) (a b : Cell) (ax fl : Bool) (c d1 d2 : ℕ) : Option (List Cell) :=
  if 1 ≤ c ∧ c ≤ B.len ax then
    (goW (uStrip B ax fl c) a b (uPort B ax fl c d1) (uPort B ax fl c (B.wid ax - 1 - d2))).bind fun r =>
      if r.2.2.1 = uPort B ax fl c d1 ∧ r.2.2.2 = uPort B ax fl c (B.wid ax - 1 - d2) then
        (go (uRest B ax fl c) (uPart B ax fl c d1) (uPart B ax fl c (B.wid ax - 1 - d2))).map
          fun Q => r.1 ++ Q ++ r.2.1
      else if r.2.2.1 = uPort B ax fl c (B.wid ax - 1 - d2) ∧ r.2.2.2 = uPort B ax fl c d1 then
        (go (uRest B ax fl c) (uPart B ax fl c (B.wid ax - 1 - d2)) (uPart B ax fl c d1)).map
          fun Q => r.1 ++ Q ++ r.2.1
      else none
  else none

/-- Two-path split at the cut of axis `ax` after `c`. -/
def trySplit (B : Box) (s t p q : Cell) (ax : Bool) (c : ℕ) : Option WRes :=
  if 1 ≤ c ∧ c ≤ B.len ax then
    if (B.cut ax c).1.mem s then
      if (B.cut ax c).1.mem p then
        (go (B.cut ax c).1 s p).bind fun P1 => (go (B.cut ax c).2 q t).map fun P2 => (P1, P2, p, q)
      else
        (go (B.cut ax c).1 s q).bind fun P1 => (go (B.cut ax c).2 p t).map fun P2 => (P1, P2, q, p)
    else
      if (B.cut ax c).2.mem p then
        (go (B.cut ax c).2 s p).bind fun P1 => (go (B.cut ax c).1 q t).map fun P2 => (P1, P2, p, q)
      else
        (go (B.cut ax c).2 s q).bind fun P1 => (go (B.cut ax c).1 p t).map fun P2 => (P1, P2, q, p)
  else none

/-- Peel: `N` is the side holding `s` (`nl`: the low side), `H` the other;
the junction at position `k`. -/
def peelN (B : Box) (ax nl : Bool) (c : ℕ) : Box := if nl then (B.cut ax c).1 else (B.cut ax c).2
def peelH (B : Box) (ax nl : Bool) (c : ℕ) : Box := if nl then (B.cut ax c).2 else (B.cut ax c).1
def peelJN (B : Box) (ax nl : Bool) (c k : ℕ) : Cell := if nl then cutLo B ax c k else cutHi B ax c k
def peelJH (B : Box) (ax nl : Bool) (c k : ℕ) : Cell := if nl then cutHi B ax c k else cutLo B ax c k

/-- Finish a peel from the result `r` of `N` and the path `PH` of `H`
(from `pH` to the junction). -/
def peelJoin (pN pH jN : Cell) (PH : List Cell) (r : WRes) : Option WRes :=
  if r.2.2.1 = pN ∧ r.2.2.2 = jN then some (r.1, PH ++ r.2.1, pN, pH)
  else if r.2.2.1 = jN ∧ r.2.2.2 = pN then some (r.1 ++ PH.reverse, r.2.1, pH, pN)
  else none

def tryPeel (B : Box) (s t p q : Cell) (ax : Bool) (c k : ℕ) : Option WRes :=
  if 1 ≤ c ∧ c ≤ B.len ax then
    let nl := decide ((B.cut ax c).1.mem s)
    let pH := if (peelH B ax nl c).mem p then p else q
    let pN := if (peelH B ax nl c).mem p then q else p
    (go (peelH B ax nl c) pH (peelJH B ax nl c k)).bind fun PH =>
      (goW (peelN B ax nl c) s t pN (peelJN B ax nl c k)).bind fun r =>
        peelJoin pN pH (peelJN B ax nl c k) PH r
  else none

end Rules

/-! ## Shapes and cut positions -/

/-- Aspect at most 7/2. -/
def aspOK (a b : ℕ) : Prop := 2 * a ≤ 7 * b ∧ 2 * b ≤ 7 * a

instance (a b : ℕ) : Decidable (aspOK a b) := by unfold aspOK; infer_instance

/-- `|2c - L|`. -/
def dist2 (c L : ℕ) : ℕ := max (2 * c) L - min (2 * c) L

/-- Cut positions of a side of length `L` (cut line `M`): parts at least 4,
aspect at most 7/2, within `max 2 (L/6)` of the middle; nearest the middle
first, then the smaller. -/
def window (L M : ℕ) : List ℕ :=
  ((List.range (L + 1)).filter fun c =>
    decide (4 ≤ c ∧ c + 4 ≤ L ∧ aspOK c M ∧ aspOK (L - c) M ∧
      (dist2 c L ≤ 4 ∨ 3 * dist2 c L ≤ L))).mergeSort
    fun x y => decide (dist2 x L < dist2 y L ∨ (dist2 x L = dist2 y L ∧ x ≤ y))

/-- Positions along a cut line: the two ends first. -/
def rowOrder (n : ℕ) : List ℕ :=
  [0, 1, n - 1, n - 2] ++ ((List.range n).filter fun k => decide (2 ≤ k ∧ k + 2 < n))

/-- The invariant of a one-path job. -/
def InvG (B : Box) (a b : Cell) : Prop :=
  4 ≤ B.w ∧ 4 ≤ B.h ∧ aspOK B.w B.h ∧ B.mem a ∧ B.mem b ∧ a ≠ b ∧ Compat B a b

instance (B : Box) (a b : Cell) : Decidable (InvG B a b) := by unfold InvG; infer_instance

/-! ## One-path leaves -/

/-- Key of a pair of cells in the general leaf tables. -/
def key5 (a b : Cell) : ℕ := ((a.1 * 32 + a.2) * 32 + b.1) * 32 + b.2

/-- Stored move word for the pair `(a, b)` (in that order) on the `w × h` box at
the origin: the one-path leaf table, then the thin exceptions. -/
def look5 (w h : ℕ) (a b : Cell) : Option ℕ :=
  ((GLeafData.tabG.lookup (w * 32 + h)).bind fun rows => rows.lookup (key5 a b)) <|>
  ((GLeafData.tabT.lookup (w * 32 + h)).bind fun rows => rows.lookup (key5 a b))

/-- Stored path from `a` to `b` on the `w × h` box at the origin (pairs are
stored in row-major order; the other order is reversed). -/
def leafRel (w h : ℕ) (a b : Cell) : Option (List Cell) :=
  if a.2 * w + a.1 < b.2 * w + b.1 then (look5 w h a b).map (decode (w * h - 1) a)
  else (look5 w h b a).map fun m => (decode (w * h - 1) b m).reverse

/-- Stored one-path leaf candidate on `B` (tables are for `h ≤ w`; a box with
`w < h` is transposed). -/
def leafCandG (B : Box) (a b : Cell) : Option (List Cell) :=
  if B.h ≤ B.w then (leafRel B.w B.h (toO B a) (toO B b)).map (List.map (tr (B.x0, B.y0)))
  else (leafRel B.h B.w (toO B a).swap (toO B b).swap).map
    (List.map fun p => (p.2 + B.x0, p.1 + B.y0))

def leafG (B : Box) (a b : Cell) : Option (List Cell) :=
  (leafCandG B a b).bind fun P => if coverB B [(a, b)] [P] then some P else none

/-! ## Two-path leaves -/

/-- Two-path leaf boxes. -/
def wIsLeaf (B : Box) : Prop := max B.w B.h ≤ 7 ∨ (min B.w B.h ≤ 7 ∧ max B.w B.h ≤ 8)

instance (B : Box) : Decidable (wIsLeaf B) := by unfold wIsLeaf; infer_instance

/-- Symmetry `k` of the `w × h` box (bit 0 flips x, bit 1 flips y, bit 2
transposes, last), from the box to its image. -/
def symF (w h k : ℕ) (p : Cell) : Cell :=
  let x := if k % 2 = 1 then w - 1 - p.1 else p.1
  let y := if (k / 2) % 2 = 1 then h - 1 - p.2 else p.2
  if (k / 4) % 2 = 1 then (y, x) else (x, y)

/-- The inverse of `symF w h k`. -/
def symB (w h k : ℕ) (p : Cell) : Cell :=
  let q := if (k / 4) % 2 = 1 then (p.2, p.1) else p
  ((if k % 2 = 1 then w - 1 - q.1 else q.1), (if (k / 2) % 2 = 1 then h - 1 - q.2 else q.2))

def keyW (s t p q : Cell) : ℕ :=
  [s, t, p, q].foldl (fun acc c => (acc * 16 + c.1) * 16 + c.2) 0

/-- A configuration in a symmetric frame: symmetry `k`, ends swapped (`e`),
image box `w × h`, cells. -/
structure WCan where
  k : ℕ
  e : Bool
  w : ℕ
  h : ℕ
  s : Cell
  t : Cell
  p : Cell
  q : Cell

def WCan.key (c : WCan) : ℕ := (c.w * 16 + c.h) * 2 ^ 32 + keyW c.s c.t c.p c.q

def wcands (w h : ℕ) (s t p q : Cell) : List WCan :=
  (List.range 8).flatMap fun k => [false, true].flatMap fun e => [false, true].map fun f =>
    ⟨k, e, (if (k / 4) % 2 = 1 then h else w), (if (k / 4) % 2 = 1 then w else h),
      symF w h k (if e then t else s), symF w h k (if e then s else t),
      symF w h k (if f then q else p), symF w h k (if f then p else q)⟩

/-- The configuration with the smallest key (the stored one). -/
def canonW (w h : ℕ) (s t p q : Cell) : WCan :=
  (wcands w h s t p q).foldl (fun best c => if c.key < best.key then c else best)
    ⟨0, false, w, h, s, t, p, q⟩

/-- Stored two-path leaf candidate on `B`, mapped back from the stored frame. -/
def leafCandW (B : Box) (s t p q : Cell) : Option WRes :=
  let c := canonW B.w B.h (toO B s) (toO B t) (toO B p) (toO B q)
  ((WLeafData.tabW.lookup (c.w * 16 + c.h)).bind fun rows => rows.lookup (keyW c.s c.t c.p c.q)).map
    fun e =>
      let π1 := if e.1 then c.q else c.p
      let π2 := if e.1 then c.p else c.q
      let A := decode e.2.1 c.s e.2.2.1
      let Bp := decode (c.w * c.h - e.2.1 - 2) π2 e.2.2.2
      let g := fun x => tr (B.x0, B.y0) (symB B.w B.h c.k x)
      if c.e then ((Bp.map g).reverse, (A.map g).reverse, g π2, g π1)
      else (A.map g, Bp.map g, g π1, g π2)

def leafW (B : Box) (s t p q : Cell) : Option WRes :=
  (leafCandW B s t p q).bind fun r =>
    if coverB B [(s, r.2.2.1), (r.2.2.2, t)] [r.1, r.2.1] then some r else none

/-! ## Choices -/

/-- Separating cut with junction: first cut (vertical first, nearest the
middle first) with the ends on different sides and a junction position
giving compatible parts. -/
def sepOK (B : Box) (a b : Cell) (ax : Bool) (c k : ℕ) : Prop :=
  let lo := (B.cut ax c).1
  let hi := (B.cut ax c).2
  let eL := if lo.mem a then a else b
  let eR := if lo.mem a then b else a
  cutLo B ax c k ≠ eL ∧ cutHi B ax c k ≠ eR ∧ Compat lo eL (cutLo B ax c k) ∧
    Compat hi (cutHi B ax c k) eR

instance (B : Box) (a b : Cell) (ax : Bool) (c k : ℕ) : Decidable (sepOK B a b ax c k) := by
  unfold sepOK; infer_instance

def sepChoice (B : Box) (a b : Cell) : Option (Bool × ℕ × ℕ) :=
  [false, true].findSome? fun ax => (window (B.len ax) (B.wid ax)).findSome? fun c =>
    if ((B.cut ax c).1.mem a ↔ (B.cut ax c).1.mem b) then none
    else (rowOrder (B.wid ax)).findSome? fun k => if sepOK B a b ax c k then some (ax, c, k) else none

/-- U-turn strips `(ax, fl, cw)`: per axis and end the narrowest even width
holding both ends (at least the narrowest allowed width), and the exact
width when it is odd; long axis first, then narrower. -/
def uList (B : Box) (a b : Cell) : List (Bool × Bool × ℕ) :=
  (([false, true].flatMap fun ax => [false, true].flatMap fun fl =>
    let L := B.len ax
    let M := B.wid ax
    let pa := if ax then a.2 - B.y0 else a.1 - B.x0
    let pb := if ax then b.2 - B.y0 else b.1 - B.x0
    let qa := if fl then L - 1 - pa else pa
    let qb := if fl then L - 1 - pb else pb
    let need := max qa qb + 1
    let cap := if 8 ≤ M then 7 * (M / 2) / 2 else 8
    let base := min (L / 2) cap
    let e := max (need + need % 2) (base - base % 2)
    let cws := [e] ++ (if base < need ∧ need ≠ e then [need] else [])
    (cws.filter fun cw => decide (4 ≤ cw ∧ cw + 4 ≤ L ∧ aspOK (L - cw) M ∧ aspOK cw M ∧
      (wIsLeaf ⟨0, 0, cw, M⟩ ∨ (cw ≤ cap ∧ (cw * M) % 2 = 0)))).map fun cw => (ax, fl, cw))).mergeSort
    fun x y => decide (((x.1 = decide (B.w < B.h)) ∧ ¬ (y.1 = decide (B.w < B.h))) ∨
      ((x.1 = decide (B.w < B.h)) = (y.1 = decide (B.w < B.h)) ∧ x.2.2 ≤ y.2.2))

/-- U-turn ports for strip `(ax, fl, cw)` and colour `c1` of the first port:
the first offset with that colour not on an end, then the first offset of
the second port not on an end with the rest compatible; accepted when the
look-ahead `plan` accepts the strip's two-path job. -/
def uPick (plan : Box → Cell → Cell → Cell → Cell → Bool) (B : Box) (a b : Cell) (ax fl : Bool)
    (cw c1 : ℕ) : Option (Bool × Bool × ℕ × ℕ × ℕ) :=
  let c := if fl then B.len ax - cw else cw
  let M := B.wid ax
  ((List.range 4).find? fun d => decide (col (uPort B ax fl c d) = c1 ∧ uPort B ax fl c d ≠ a ∧
      uPort B ax fl c d ≠ b)).bind fun d1 =>
    ((List.range 4).find? fun d => decide (uPort B ax fl c (M - 1 - d) ≠ a ∧
        uPort B ax fl c (M - 1 - d) ≠ b ∧
        Compat (uRest B ax fl c) (uPart B ax fl c d1) (uPart B ax fl c (M - 1 - d)))).bind fun d2 =>
      if plan (uStrip B ax fl c) a b (uPort B ax fl c d1) (uPort B ax fl c (M - 1 - d2)) then
        some (ax, fl, c, d1, d2)
      else none

def uChoice (plan : Box → Cell → Cell → Cell → Cell → Bool) (B : Box) (a b : Cell) :
    Option (Bool × Bool × ℕ × ℕ × ℕ) :=
  (uList B a b).findSome? fun x => [0, 1].findSome? fun c1 => uPick plan B a b x.1 x.2.1 x.2.2 c1

/-- Two-path steps. -/
inductive WStep where
  | split (ax : Bool) (c : ℕ)
  | peel (ax : Bool) (c k : ℕ)

def wAxes (B : Box) : List Bool := if B.h ≤ B.w then [false, true] else [true, false]

def wCuts (B : Box) (ax : Bool) : List ℕ :=
  (window (B.len ax) (B.wid ax)).filter fun c => decide ((c * B.wid ax) % 2 = 0)

/-- `x` and `y` are on different sides of the cut. -/
def sepd (B : Box) (ax : Bool) (c : ℕ) (x y : Cell) : Prop :=
  ¬ ((B.cut ax c).1.mem x ↔ (B.cut ax c).1.mem y)

instance (B : Box) (ax : Bool) (c : ℕ) (x y : Cell) : Decidable (sepd B ax c x y) := by
  unfold sepd; infer_instance

/-- A corner cell of `N` next to both `s` and `t`. -/
def trappedB (N : Box) (s t : Cell) : Prop :=
  ∃ c ∈ [(N.x0, N.y0), (N.x0 + N.w - 1, N.y0), (N.x0, N.y0 + N.h - 1),
    (N.x0 + N.w - 1, N.y0 + N.h - 1)], d1 s c = 1 ∧ d1 t c = 1
  where d1 (p q : Cell) : ℕ := (p.1 - q.1) + (q.1 - p.1) + ((p.2 - q.2) + (q.2 - p.2))

instance (N : Box) (s t : Cell) : Decidable (trappedB N s t) := by
  unfold trappedB; infer_instance

/-- The peel junction: from the end of the cut line away from `pN`, the first
of four positions with the colour of `pH`, not on `s`, `t`, `pN`, partner not
on `pH`, the kept side not trapped. -/
def peelK (B : Box) (ax nl : Bool) (c : ℕ) (s t pN pH : Cell) : Option ℕ :=
  let W := B.wid ax
  let pos := if ax then pN.1 - B.x0 else pN.2 - B.y0
  let ks := if 2 * pos < W then [W - 1, W - 2, W - 3, W - 4] else [0, 1, 2, 3]
  ks.find? fun k => decide (col (peelJN B ax nl c k) = col pH ∧ peelJN B ax nl c k ≠ s ∧
    peelJN B ax nl c k ≠ t ∧ peelJN B ax nl c k ≠ pN ∧ peelJH B ax nl c k ≠ pH ∧
    ¬ trappedB (peelN B ax nl c) s t)

def wChoice (B : Box) (s t p q : Cell) : Option WStep :=
  (wAxes B).findSome? fun ax =>
    match (wCuts B ax).find? (fun c => decide (sepd B ax c s t ∧ sepd B ax c p q)) with
    | some c => some (WStep.split ax c)
    | none => (wCuts B ax).findSome? fun c =>
        if ¬ sepd B ax c s t ∧ sepd B ax c p q then
          let nl := decide ((B.cut ax c).1.mem s)
          let pH := if (peelH B ax nl c).mem p then p else q
          let pN := if (peelH B ax nl c).mem p then q else p
          (peelK B ax nl c s t pN pH).map fun k => WStep.peel ax c k
        else none

/-- The invariant guard of a two-path job. -/
def WGuard (B : Box) (s t p q : Cell) : Prop :=
  4 ≤ B.w ∧ 4 ≤ B.h ∧ aspOK B.w B.h ∧ ((B.w * B.h) % 2 = 0 ∨ wIsLeaf B) ∧
    B.mem s ∧ B.mem t ∧ B.mem p ∧ B.mem q

instance (B : Box) (s t p q : Cell) : Decidable (WGuard B s t p q) := by
  unfold WGuard; infer_instance

/-- Look-ahead: the two-path rules with the one-path children only checked
for their invariant. -/
def wPlan : ℕ → Box → Cell → Cell → Cell → Cell → Bool
  | 0, _, _, _, _, _ => false
  | n + 1, B, s, t, p, q =>
    if ¬ WGuard B s t p q then false
    else if wIsLeaf B then (leafW B s t p q).isSome
    else match wChoice B s t p q with
      | none => false
      | some (WStep.split ax c) =>
        let lo := (B.cut ax c).1
        let hi := (B.cut ax c).2
        let Hs := if lo.mem s then lo else hi
        let Ht := if lo.mem s then hi else lo
        let ps := if Hs.mem p then p else q
        let pt := if Hs.mem p then q else p
        decide (InvG Hs s ps ∧ InvG Ht pt t)
      | some (WStep.peel ax c k) =>
        let nl := decide ((B.cut ax c).1.mem s)
        let pH := if (peelH B ax nl c).mem p then p else q
        let pN := if (peelH B ax nl c).mem p then q else p
        decide (InvG (peelH B ax nl c) pH (peelJH B ax nl c k)) &&
          wPlan n (peelN B ax nl c) s t pN (peelJN B ax nl c k)

/-! ## The construction -/

/-- One-path leaf boxes (for `h ≤ w`). -/
def gIsLeaf (B : Box) : Prop := B.w ≤ 7 ∨ (B.w ≤ 9 ∧ B.h ≤ 7)

instance (B : Box) : Decidable (gIsLeaf B) := by unfold gIsLeaf; infer_instance

/-- One step of the one-path rules on a box with `h ≤ w`. -/
def gcore (go : Box → Cell → Cell → Option (List Cell))
    (goW : Box → Cell → Cell → Cell → Cell → Option WRes)
    (plan : Box → Cell → Cell → Cell → Cell → Bool) (B : Box) (a b : Cell) : Option (List Cell) :=
  if ¬ InvG B a b then none
  else if gIsLeaf B then leafG B a b
  else leafG B a b <|>
    match sepChoice B a b with
    | some x => trySep go B a b x.1 x.2.1 x.2.2
    | none =>
      match uChoice plan B a b with
      | some x => tryU go goW B a b x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2
      | none => none

mutual
def gG : ℕ → Box → Cell → Cell → Option (List Cell)
  | 0, _, _, _ => none
  | n + 1, B, a, b =>
    if B.h ≤ B.w then gcore (gG n) (gW n) (wPlan n) B a b
    else (gcore (gG n) (gW n) (wPlan n) B.T a.swap b.swap).map (List.map Prod.swap)

def gW : ℕ → Box → Cell → Cell → Cell → Cell → Option WRes
  | 0, _, _, _, _, _ => none
  | n + 1, B, s, t, p, q =>
    if ¬ WGuard B s t p q then none
    else if wIsLeaf B then leafW B s t p q
    else match wChoice B s t p q with
      | none => none
      | some (WStep.split ax c) => trySplit (gG n) B s t p q ax c
      | some (WStep.peel ax c k) => tryPeel (gG n) (gW n) B s t p q ax c k
end

/-- The general st-path: `gG` with fuel `w + h`. -/
def gPath (B : Box) (a b : Cell) : Option (List Cell) := gG (B.w + B.h) B a b

/-! ## Soundness -/

section Sound
variable {go : Box → Cell → Cell → Option (List Cell)}
  {goW : Box → Cell → Cell → Cell → Cell → Option WRes}

def GoodG (go : Box → Cell → Cell → Option (List Cell)) : Prop :=
  ∀ B a b P, go B a b = some P → Cover B [(a, b)] [P]

def GoodW (goW : Box → Cell → Cell → Cell → Cell → Option WRes) : Prop :=
  ∀ B s t p q r, goW B s t p q = some r → WCover B s t r

theorem trySep_sound (hg : GoodG go) {B : Box} {a b : Cell} {ax : Bool} {c k : ℕ}
    {P : List Cell} (h : trySep go B a b ax c k = some P) : Cover B [(a, b)] [P] := by
  unfold trySep at h
  split_ifs at h with hc ha
  · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨P1, h1, P2, h2, rfl⟩ := h
    exact glue2 (hg _ _ _ _ h1) (hg _ _ _ _ h2) (cut_part hc.2) (Box.cut_disj B ax c) (cut_adj hc.1)
  · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨P1, h1, P2, h2, rfl⟩ := h
    exact glue2 (hg _ _ _ _ h1) (hg _ _ _ _ h2) (cut_part' hc.2) (cut_disj' B ax c)
      (cut_adj hc.1).symm

theorem uPort_adj {B : Box} {ax fl : Bool} {c k : ℕ} (hc : 1 ≤ c) :
    Adj (uPort B ax fl c k) (uPart B ax fl c k) := by
  unfold uPort uPart; cases fl
  · exact cut_adj hc
  · exact (cut_adj hc).symm

theorem uStrip_part {B : Box} {ax fl : Bool} {c : ℕ} (hc : c ≤ B.len ax) (p : Cell) :
    B.mem p ↔ (uStrip B ax fl c).mem p ∨ (uRest B ax fl c).mem p := by
  unfold uStrip uRest; cases fl
  · exact cut_part hc p
  · exact cut_part' hc p

theorem uStrip_disj (B : Box) (ax fl : Bool) (c : ℕ) (p : Cell) :
    (uStrip B ax fl c).mem p → ¬ (uRest B ax fl c).mem p := by
  unfold uStrip uRest; cases fl
  · exact Box.cut_disj B ax c p
  · exact cut_disj' B ax c p

theorem tryU_sound (hg : GoodG go) (hw : GoodW goW) {B : Box} {a b : Cell} {ax fl : Bool}
    {c d1 d2 : ℕ} {P : List Cell} (h : tryU go goW B a b ax fl c d1 d2 = some P) :
    Cover B [(a, b)] [P] := by
  unfold tryU at h
  split_ifs at h with hc
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨r, hr, h⟩ := h
  have hW := hw _ _ _ _ _ _ hr
  obtain ⟨P1, P2, π1, π2⟩ := r
  unfold WCover at hW
  dsimp only at h hW
  split_ifs at h with e1 e2
  · simp only [Option.map_eq_some_iff] at h
    obtain ⟨Q, hQ, rfl⟩ := h
    obtain ⟨rfl, rfl⟩ := e1
    exact glue3 hW (hg _ _ _ _ hQ) (uStrip_part hc.2) (uStrip_disj B ax fl c) (uPort_adj hc.1)
      (uPort_adj hc.1).symm
  · simp only [Option.map_eq_some_iff] at h
    obtain ⟨Q, hQ, rfl⟩ := h
    obtain ⟨rfl, rfl⟩ := e2
    exact glue3 hW (hg _ _ _ _ hQ) (uStrip_part hc.2) (uStrip_disj B ax fl c) (uPort_adj hc.1)
      (uPort_adj hc.1).symm

theorem trySplit_sound (hg : GoodG go) {B : Box} {s t p q : Cell} {ax : Bool} {c : ℕ}
    {r : WRes} (h : trySplit go B s t p q ax c = some r) : WCover B s t r := by
  unfold trySplit at h
  split_ifs at h with hc hs hp hp <;>
  · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨P1, h1, P2, h2, rfl⟩ := h
    first
    | exact glueTwo (hg _ _ _ _ h1) (hg _ _ _ _ h2) (cut_part hc.2) (Box.cut_disj B ax c)
    | exact glueTwo (hg _ _ _ _ h1) (hg _ _ _ _ h2) (cut_part' hc.2) (cut_disj' B ax c)

theorem peel_part {B : Box} {ax nl : Bool} {c : ℕ} (hc : c ≤ B.len ax) (p : Cell) :
    B.mem p ↔ (peelN B ax nl c).mem p ∨ (peelH B ax nl c).mem p := by
  unfold peelN peelH; cases nl
  · exact cut_part' hc p
  · exact cut_part hc p

theorem peel_disj (B : Box) (ax nl : Bool) (c : ℕ) (p : Cell) :
    (peelN B ax nl c).mem p → ¬ (peelH B ax nl c).mem p := by
  unfold peelN peelH; cases nl
  · exact cut_disj' B ax c p
  · exact Box.cut_disj B ax c p

theorem peel_adj {B : Box} {ax nl : Bool} {c k : ℕ} (hc : 1 ≤ c) :
    Adj (peelJH B ax nl c k) (peelJN B ax nl c k) := by
  unfold peelJH peelJN; cases nl
  · exact cut_adj hc
  · exact (cut_adj hc).symm

theorem peelJoin_sound {B N H : Box} {s t pN pH jN jH : Cell} {PH : List Cell} {r r' : WRes}
    (hN : WCover N s t r) (hH : Cover H [(pH, jH)] [PH])
    (hpart : ∀ p, B.mem p ↔ N.mem p ∨ H.mem p) (hdisj : ∀ p, N.mem p → ¬ H.mem p)
    (hadj : Adj jH jN) (h : peelJoin pN pH jN PH r = some r') : WCover B s t r' := by
  obtain ⟨Q1, Q2, π1, π2⟩ := r
  unfold WCover at hN
  unfold peelJoin at h
  dsimp only at h hN
  by_cases e1 : π1 = pN ∧ π2 = jN
  · rw [ite_eq_left e1] at h
    simp only [Option.some.injEq] at h
    subst h
    obtain ⟨rfl, rfl⟩ := e1
    exact gluePeel1 hN hH hpart hdisj hadj
  · rw [ite_eq_right e1] at h
    by_cases e2 : π1 = jN ∧ π2 = pN
    · rw [ite_eq_left e2] at h
      simp only [Option.some.injEq] at h
      subst h
      obtain ⟨rfl, rfl⟩ := e2
      exact gluePeel2 hN hH hpart hdisj hadj.symm
    · rw [ite_eq_right e2] at h
      exact absurd h (by simp)

theorem tryPeel_sound (hg : GoodG go) (hw : GoodW goW) {B : Box} {s t p q : Cell} {ax : Bool}
    {c k : ℕ} {r : WRes} (h : tryPeel go goW B s t p q ax c k = some r) : WCover B s t r := by
  unfold tryPeel at h
  by_cases hc : 1 ≤ c ∧ c ≤ B.len ax
  · rw [ite_eq_left hc] at h
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨PH, hPH, r', hr', h⟩ := h
    exact peelJoin_sound (hw _ _ _ _ _ _ hr') (hg _ _ _ _ hPH) (peel_part hc.2)
      (peel_disj B ax _ c) (peel_adj hc.1) h
  · rw [ite_eq_right hc] at h
    exact absurd h (by simp)

theorem leafG_sound {B : Box} {a b : Cell} {P : List Cell} (h : leafG B a b = some P) :
    Cover B [(a, b)] [P] := by
  unfold leafG at h
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨P', -, h⟩ := h
  split_ifs at h with hc
  simp only [Option.some.injEq] at h
  subst h
  exact coverB_sound hc

theorem leafW_sound {B : Box} {s t p q : Cell} {r : WRes} (h : leafW B s t p q = some r) :
    WCover B s t r := by
  unfold leafW at h
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨r', -, h⟩ := h
  split_ifs at h with hc
  simp only [Option.some.injEq] at h
  subst h
  exact coverB_sound hc

end Sound

theorem orElse_some {α : Type*} {x : Option α} {y : Unit → Option α} {v : α}
    (h : HOrElse.hOrElse x y = some v) : x = some v ∨ y () = some v := by
  cases x with
  | none => right; simpa using h
  | some u => left; simpa using h

theorem gcore_sound {go : Box → Cell → Cell → Option (List Cell)}
    {goW : Box → Cell → Cell → Cell → Cell → Option WRes}
    {plan : Box → Cell → Cell → Cell → Cell → Bool} (hg : GoodG go) (hw : GoodW goW)
    {B : Box} {a b : Cell} {P : List Cell} (h : gcore go goW plan B a b = some P) :
    Cover B [(a, b)] [P] := by
  unfold gcore at h
  split_ifs at h with h1 h2
  · exact leafG_sound h
  · rcases orElse_some h with h | h
    · exact leafG_sound h
    · split at h
      · exact trySep_sound hg h
      · split at h
        · exact tryU_sound hg hw h
        · exact absurd h (by simp)

/-- Soundness of the general construction: every returned path (pair of
paths) is a cover. -/
theorem gen_sound : ∀ n, GoodG (gG n) ∧ GoodW (gW n)
  | 0 => ⟨fun _ _ _ _ h => by simp [gG] at h, fun _ _ _ _ _ _ h => by simp [gW] at h⟩
  | n + 1 => by
    obtain ⟨hg, hw⟩ := gen_sound n
    refine ⟨fun B a b P h => ?_, fun B s t p q r h => ?_⟩
    · simp only [gG] at h
      split_ifs at h with hhw
      · exact gcore_sound hg hw h
      · simp only [Option.map_eq_some_iff] at h
        obtain ⟨P', hP', rfl⟩ := h
        have := (gcore_sound hg hw hP').transpose
        simpa [Box.T_T] using this
    · simp only [gW] at h
      split_ifs at h with h1 h2
      · exact leafW_sound h
      · split at h
        · exact absurd h (by simp)
        · exact trySplit_sound hg h
        · exact tryPeel_sound hg hw h

/-- Any path returned by `gPath` is a Hamiltonian path of the box between the
given ends. -/
theorem gPath_sound {B : Box} {a b : Cell} {P : List Cell} (h : gPath B a b = some P) :
    Cover B [(a, b)] [P] :=
  (gen_sound _).1 B a b P h

end StGilbert
