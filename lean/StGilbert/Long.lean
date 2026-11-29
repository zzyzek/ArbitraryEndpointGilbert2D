/-
SPDX-License-Identifier: CC0-1.0
Dedicated to the public domain under CC0 1.0 Universal.
-/
import StGilbert.Path

/-!
# Long boxes: definitions

Paths on long boxes, built from the proven pieces: corner jobs (`stPath`
under `Inv1`), one-interior jobs (`onePath`), two-path jobs (`wGo`). Every
choice mirrors the deterministic rules of `provable/c/tlong.c` (`lcD`,
`lsD`, `ltD`), which were checked exhaustively on many box sizes.

Frames: a job is moved to the frame with its long side vertical (`lsw`) and,
for corner and one-interior jobs, its first end next to `(0,0)`.

* `lcGo`, corner job of any aspect. Ends on opposite short sides: a cut
  across at `m = V/2` (made even when `U` is odd), the junction on the side
  of the second end. Ends on one short side: a cut along at `c = U/2` (made
  even when `V` is odd), the columns joined at the top. Junction cells by
  colour.
* `lsGo`, one-interior job of any aspect (`p` at the bottom left, `x`
  anywhere): a corner job when `x` is next to a corner; a top part with `x`
  above a corner job; a ring with `p` in the two-path box; a ring with a
  corner job below the two-path box; a column split.
* `ltCan`, both ends interior, long side vertical: a long split, a band, a
  ring.
-/

namespace StGilbert.Long

open StGilbert.Two

/-- The frame of a box with its long side vertical (`sw` when wider than tall). -/
def lsw (B : Box) : Bool := decide (B.h < B.w)

/-- `v` clamped to `[lo, hi]`. -/
def clampN (v lo hi : ℕ) : ℕ := max lo (min v hi)

/-- Least thickness, in rows, of a part beside a cut and of the part beyond
a band or a ring, in a box of width `U`: about a third of the width, so that
no part of the path runs along a thin strip. -/
def abL (U : ℕ) : ℕ := max 8 ((U + 2) / 3)

/-- The colour a path end needs next to `a` in box `L`: the other colour in
an even box, the corner colour in an odd one. -/
def needC (L : Box) (a : Cell) : ℕ := if evenB L then 1 - col a else (L.x0 + L.y0) % 2

/-! ## Long corner jobs -/

/-- A long corner job in its frame: `U × V` at the origin, `a` next to `(0,0)`. -/
def lcCan (go : Box → Cell → Cell → Option (List Cell)) (U V : ℕ) (a b : Cell) :
    Option (List Cell) :=
  if V ≤ b.2 + 2 then
    let m := if U % 2 = 1 then V / 2 - V / 2 % 2 else V / 2
    let L : Box := ⟨0, 0, U, m⟩
    let jx := if b.1 ≤ 1 then 0 else U - 2
    let j := pickC (jx, m - 1) (jx + 1, m - 1) (needC L a)
    (go L a j).bind fun P1 => (go ⟨0, m, U, V - m⟩ (j.1, m) b).map fun P2 => P1 ++ P2
  else
    let c := if V % 2 = 1 then U / 2 - U / 2 % 2 else U / 2
    let L : Box := ⟨0, 0, c, V⟩
    let j := pickC (c - 1, V - 1) (c - 1, V - 2) (needC L a)
    (go L a j).bind fun P1 => (go ⟨c, 0, U - c, V⟩ (c, j.2) b).map fun P2 => P1 ++ P2

/-- Long corner jobs with fuel `n`. Only boxes of aspect above 3 are cut;
a box of aspect at most 3 is a corner job or fails. -/
def lcGo : ℕ → Box → Cell → Cell → Option (List Cell)
  | 0, _, _, _ => none
  | n + 1, B, a, b =>
    if Inv1 B a b then some (stPath B a b) else
    if ShapeOK B then none else
    match nearK B a, nearK B b with
    | some k, some _ =>
      (lcCan (lcGo n) (fU B (lsw B)) (fV B (lsw B)) (ffr B k (lsw B) a) (ffr B k (lsw B) b)).map
        (List.map (fto B k (lsw B)))
    | _, _ => none

/-! ## Two-path boxes and rings -/

/-- A W job on box `M` in the frame `(k, sw)` with layout `lp`; the result
mapped back to `M`. -/
def wAt (n : ℕ) (M : Box) (k : Bool × Bool) (sw lp : Bool) (s t pa pb : Cell) : Option ZRes :=
  if ¬ (M.mem s ∧ M.mem t ∧ M.mem pa ∧ M.mem pb) then none else
  (wGo n lp (fU M sw) (fV M sw) (ffr M k sw s) (ffr M k sw t) (ffr M k sw pa) (ffr M k sw pb)).map
    (wBack (fto M k sw))

/-- Join a two-path result `z` (from `s` to `pb` and from `pa` to `t` when
`z.2.2`, else from `s` to `pa` and from `pb` to `t`) with an outer path `Q`
from the cell next to `pa` to the cell next to `pb`. -/
def ringJoin (z : ZRes) (Q : List Cell) : List Cell :=
  if z.2.2 then z.1 ++ Q.reverse ++ z.2.1 else z.1 ++ Q ++ z.2.1

/-- Ring over the two-path box `M = [0, W) × [y0, y0 + H)` in a box of width
`W + ws` and height `V`, layout O: port `pa` on the right side of `M` next
to its bottom-right corner, `pb` on its top side next to its top-left
corner. The strip `[W, W + ws) × [y0, V)` runs up from next to `pa`; the
part `[0, W) × [y0 + H, V)` runs from the top of the strip to next to `pb`. -/
def ringO (n : ℕ) (W ws y0 H V : ℕ) (s t : Cell) : Option (List Cell) :=
  let M : Box := ⟨0, y0, W, H⟩
  let S : Box := ⟨W, y0, ws, V - y0⟩
  let A : Box := ⟨0, y0 + H, W, V - y0 - H⟩
  if ¬ (4 ≤ W ∧ 4 ≤ ws ∧ 4 ≤ H ∧ y0 + H + 4 ≤ V ∧ ShapeOK M ∧ evenB M) then none else
  [(W - 1, y0), (W - 1, y0 + 1)].findSome? fun pa =>
    [(0, y0 + H - 1), (1, y0 + H - 1)].findSome? fun pb =>
      (wAt (W + H + 1) M (false, false) false false s t pa pb).bind fun z =>
        [V - 1, V - 2].findSome? fun ry =>
          (lcGo n S (W, pa.2) (W, ry)).bind fun PS =>
            (lcGo n A (W - 1, ry) (pb.1, y0 + H)).map fun PA => ringJoin z (PS ++ PA)

/-- Ring around the two-path box `M = [0, W) × [a, a + H)` with a part below
it: port `pb` on the bottom side of `M` next to its bottom-left corner,
`pa` on its top side next to its top-right corner (layout P, transposed and
mirrored). From next to `pb`: down `[0, W) × [0, a)` to its bottom right,
up the strip `[W, W + ws) × [0, V)`, down `[0, W) × [a + H, V)` to next to
`pa`. -/
def ringP (n : ℕ) (W ws a H V : ℕ) (s t : Cell) : Option (List Cell) :=
  let M : Box := ⟨0, a, W, H⟩
  let D : Box := ⟨0, 0, W, a⟩
  let S : Box := ⟨W, 0, ws, V⟩
  let A : Box := ⟨0, a + H, W, V - a - H⟩
  if ¬ (4 ≤ W ∧ 4 ≤ ws ∧ 4 ≤ a ∧ 4 ≤ H ∧ a + H + 4 ≤ V ∧ ShapeOK M ∧ evenB M) then none else
  [(W - 1, a + H - 1), (W - 2, a + H - 1)].findSome? fun pa =>
    [(0, a), (1, a)].findSome? fun pb =>
      (wAt (W + H + 1) M (true, false) true true s t pa pb).bind fun z =>
        [0, 1].findSome? fun dy => [V - 1, V - 2].findSome? fun sy =>
          (lcGo n D (pb.1, a - 1) (W - 1, dy)).bind fun PD =>
            (lcGo n S (W, dy) (W, sy)).bind fun PS =>
              (lcGo n A (W - 1, sy) (pa.1, a + H)).map fun PA =>
                ringJoin z (PA.reverse ++ PS.reverse ++ PD.reverse)

/-- Strip widths of a ring in a box of width `U`, in order: half the width
(two lanes of equal width), then about a quarter. -/
def wsL (U : ℕ) : List ℕ := [U / 2, U / 2 + 1, max 4 (U / 4), max 4 (U / 4) + 1]

/-! ## Long one-interior jobs -/

/-- A long one-interior job in its frame: `U × V` at the origin, `p` next to
`(0,0)`, `U ≤ V`. -/
def lsCan (lc : Box → Cell → Cell → Option (List Cell)) (ls : Box → Cell → Cell → Option (List Cell))
    (n : ℕ) (U V : ℕ) (p x : Cell) : Option (List Cell) :=
  let O : Box := boxO U V
  let mir : Cell → Cell := ffr O (true, false) false
  if ¬ (O.mem p ∧ O.mem x) then none else
  -- 1. x next to a corner: a corner job
  (if (nearK O x).isSome then lc O p x else none) <|>
  -- 2. a top part with x, a corner job below
  ([3 * U, 3 * U - 1, V - abL U, V - abL U - 1].findSome? fun ht =>
    if abL U ≤ V - ht ∧ ht + 4 ≤ V ∧ V - ht ≤ x.2 ∧ ht ≤ 3 * U then
      let m := V - ht
      let L : Box := ⟨0, 0, U, m⟩
      let j := pickC (U - 1, m - 1) (U - 2, m - 1) (needC L p)
      (lc L p j).bind fun P1 => (onePath ⟨0, m, U, ht⟩ (j.1, m) x).map fun P2 => P1 ++ P2
    else none) <|>
  -- 3. a ring with p in the two-path box
  ((wsL U).findSome? fun ws => [0, 1].findSome? fun dh =>
    let H := max (x.2 + 1) (U - ws) + dh
    if x.1 + ws < U ∧ H ≤ 3 * (U - ws) ∧ H + abL U ≤ V then ringO n (U - ws) ws 0 H V p x else none) <|>
  -- 4. a ring with a corner job below the two-path box, the strip away from x
  (let m := decide (U / 2 ≤ x.1)
   let p' := if m then mir p else p
   let x' := if m then mir x else x
   let amin := max 8 ((U + 2) / 3)
   ((wsL U).findSome? fun ws => [0, 1].findSome? fun dh => [0, 1].findSome? fun da =>
      let H := U - ws + dh
      let a := clampN (x'.2 - H / 2) amin (V - 4 - H) + da
      if a ≤ x'.2 ∧ x'.2 < a + H ∧ a + H + abL U ≤ V then
        [0, 1].findSome? fun ex =>
          (lc ⟨0, 0, U, a⟩ p' (ex, a - 1)).bind fun P0 =>
            (ringO n (U - ws) ws a H V (ex, a) x').map fun P1 => P0 ++ P1
      else none).map fun P => if m then P.map mir else P) <|>
  -- 5. a column split: a corner job up the left column, a one-interior job down the right
  ([U / 2, U / 2 + 1, U / 2 - 1].findSome? fun c =>
    if c ≤ x.1 ∧ 4 ≤ c ∧ c + 4 ≤ U then
      let L : Box := ⟨0, 0, c, V⟩
      let j := pickC (c - 1, V - 1) (c - 1, V - 2) (needC L p)
      (lc L p j).bind fun P1 => (ls ⟨c, 0, U - c, V⟩ (c, j.2) x).map fun P2 => P1 ++ P2
    else none)

/-- Long one-interior jobs without the column split (step 5), with fuel `n`:
the job of the right column of a column split. -/
def lsGo1 : ℕ → Box → Cell → Cell → Option (List Cell)
  | 0, _, _, _ => none
  | n + 1, B, p, x =>
    if ShapeOK B then onePath B p x else
    if ¬ B.mem x then none else
    match nearK B p with
    | none => none
    | some k =>
      (lsCan (lcGo (n + 1)) (fun _ _ _ => none) (n + 1) (fU B (lsw B)) (fV B (lsw B))
          (ffr B k (lsw B) p) (ffr B k (lsw B) x)).map (List.map (fto B k (lsw B)))

/-- Long one-interior jobs with fuel `n`. The right column of a column split
is solved without a further column split, so column widths halve at most
once. -/
def lsGo : ℕ → Box → Cell → Cell → Option (List Cell)
  | 0, _, _, _ => none
  | n + 1, B, p, x =>
    if ShapeOK B then onePath B p x else
    if ¬ B.mem x then none else
    match nearK B p with
    | none => none
    | some k =>
      (lsCan (lcGo (n + 1)) (lsGo1 n) (n + 1) (fU B (lsw B)) (fV B (lsw B)) (ffr B k (lsw B) p)
          (ffr B k (lsw B) x)).map (List.map (fto B k (lsw B)))

/-! ## Both ends interior -/

/-- Long split: a cut across between the ends near the middle, both parts at
least `abL U` rows tall. -/
def ltSplit (n : ℕ) (U V : ℕ) (s t : Cell) : Option (List Cell) :=
  let lo := if s.2 ≤ t.2 then s else t
  let hi := if s.2 ≤ t.2 then t else s
  let m0 := clampN (V / 2) (lo.2 + 1) hi.2
  ([m0, m0 + 1, m0 - 1].findSome? fun m =>
    if lo.2 < m ∧ m ≤ hi.2 ∧ abL U ≤ m ∧ abL U ≤ V - m then
      let L : Box := ⟨0, 0, U, m⟩
      [0, U - 2].findSome? fun jx =>
        let j := pickC (jx, m - 1) (jx + 1, m - 1) (needC L lo)
        (lsGo n L j lo).bind fun P1 => (lsGo n ⟨0, m, U, V - m⟩ (j.1, m) hi).map fun P2 =>
          P1.reverse ++ P2
    else none).map fun P => if s.2 ≤ t.2 then P else P.reverse

/-- Band with `s` in the left column and `t` in the right column (`s.1 < t.1`);
column cuts near the thirds of the width. The band touches the bottom
(no part below, no middle column) when the lower end is at most
`max 8 ⌈U/3⌉` rows up; otherwise the part below has aspect at most 3.
The part above the band is at least `abL U` rows tall. -/
def bandCan (n : ℕ) (U V : ℕ) (s t : Cell) : Option (List Cell) :=
  let l := min s.2 t.2
  let h := max s.2 t.2
  let ab := max 8 ((U + 2) / 3)
  let H0 := max 4 (if l ≤ ab then max (h + 1) (U / 3) else max (h - l + 1) (U / 3))
  [0, 1].findSome? fun dh => [0, 1].findSome? fun da =>
    let H := H0 + dh
    let a := if l ≤ ab then 0 else clampN (l - (H - (h - l + 1)) / 2) ab (V - 4 - H) + da
    if (a = 0 ∧ da = 1) ∨ l < a ∨ a + H ≤ h ∨ V < a + H + abL U then none else
    let cw := max 4 ((H + 2) / 3)
    let bb := a + H
    [0, 1].findSome? fun d1 => [0, 1].findSome? fun d2 =>
      let c1 := max (max (s.1 + 1) cw) (min (U / 3) (t.1 - cw)) + d1
      if a = 0 then
        if d2 = 1 ∨ t.1 < c1 ∨ U < c1 + 4 ∨ ¬ ShapeOK ⟨0, 0, c1, H⟩ ∨ ¬ ShapeOK ⟨c1, 0, U - c1, H⟩ then
          none
        else
          [0, 1].findSome? fun u => [0, 1].findSome? fun v =>
            (onePath ⟨0, 0, c1, H⟩ (u, H - 1) s).bind fun P1 =>
              (lcGo n ⟨0, H, U, V - H⟩ (u, H) (U - 1 - v, H)).bind fun P2 =>
                (onePath ⟨c1, 0, U - c1, H⟩ (U - 1 - v, H - 1) t).map fun P3 =>
                  P1.reverse ++ P2 ++ P3
      else
        let c2 := min (min t.1 (U - cw)) (max (U - U / 3) (c1 + cw)) - d2
        if c2 < c1 + cw ∨ t.1 < c2 ∨ ¬ ShapeOK ⟨0, a, c1, H⟩ ∨ ¬ ShapeOK ⟨c1, a, c2 - c1, H⟩ ∨
            ¬ ShapeOK ⟨c2, a, U - c2, H⟩ then none
        else
          [0, 1].findSome? fun u => [0, 1].findSome? fun v => [0, 1].findSome? fun z =>
            [0, 1].findSome? fun y =>
              (onePath ⟨0, a, c1, H⟩ (u, bb - 1) s).bind fun P1 =>
                (lsGo n ⟨0, bb, U, V - bb⟩ (u, bb) (c2 - 1 - v, bb)).bind fun P2 =>
                  (cGo ⟨c1, a, c2 - c1, H⟩ (c2 - 1 - v, bb - 1) (c1 + z, a)).bind fun P3 =>
                    (lsGo n ⟨0, 0, U, a⟩ (U - 1 - y, a - 1) (c1 + z, a - 1)).bind fun P4 =>
                      (onePath ⟨c2, a, U - c2, H⟩ (U - 1 - y, a) t).map fun P5 =>
                        P1.reverse ++ P2 ++ P3 ++ P4.reverse ++ P5

/-- Ring with both ends in the two-path box (strip on the right; `s`, `t`
left of it). The part above the two-path box is at least `abL U` rows tall,
the corner job below it at least `max 8 (U / 6)`. -/
def ringCan (n : ℕ) (U V : ℕ) (s t : Cell) : Option (List Cell) :=
  let l := min s.2 t.2
  let h := max s.2 t.2
  (wsL U).findSome? fun ws =>
    let W := U - ws
    if W ≤ s.1 ∨ W ≤ t.1 then none else
    ([0, 1].findSome? fun dh =>
      let H := max (h + 1) W + dh
      if H ≤ 3 * W ∧ H + abL U ≤ V then ringO n W ws 0 H V s t else none) <|>
    ([0, 1].findSome? fun dh => [0, 1].findSome? fun da =>
      let H := max (h - l + 2) W + dh
      let a1 := clampN (l - (H - (h - l + 1)) / 2) 8 (V - 4 - H)
      let a2 := if l ≤ a1 ∧ 9 ≤ l then l - 1 else a1
      let a := a2 - da
      if H ≤ 3 * W ∧ max 8 (U / 6) ≤ a ∧ a ≤ l ∧ h < a + H ∧ a + H + abL U ≤ V then ringP n W ws a H V s t
      else none)

/-- Both ends interior on `U × V` at the origin, long side vertical. -/
def ltCan (n : ℕ) (U V : ℕ) (s t : Cell) : Option (List Cell) :=
  let O : Box := boxO U V
  let my : Cell → Cell := ffr O (false, true) false
  let mx : Cell → Cell := ffr O (true, false) false
  if ¬ (O.mem s ∧ O.mem t) then none else
  ltSplit n U V s t <|>
  ([false, true].findSome? fun fl =>
    let f1 := if fl then my s else s
    let f2 := if fl then my t else t
    let back := fun P : List Cell => if fl then P.map my else P
    ((if f1.1 < f2.1 then bandCan n U V f1 f2
      else if f2.1 < f1.1 then (bandCan n U V f2 f1).map List.reverse else none).map back) <|>
    (([false, true].findSome? fun sd =>
      if sd then (ringCan n U V (mx f1) (mx f2)).map (List.map mx) else ringCan n U V f1 f2).map back))

/-- Both ends interior on any box: the frame with the long side vertical. -/
def ltGo (B : Box) (s t : Cell) : Option (List Cell) :=
  let sw := lsw B
  let k : Bool × Bool := (false, false)
  if ¬ (B.mem s ∧ B.mem t) then none else
  (ltCan (B.w + B.h + 1) (fU B sw) (fV B sw) (ffr B k sw s) (ffr B k sw t)).map (List.map (fto B k sw))

/-- A path on a long box: a one-interior job when an end is next to a
corner, else both ends interior. -/
def longPath (B : Box) (s t : Cell) : Option (List Cell) :=
  if (nearK B s).isSome then lsGo (B.w + B.h + 1) B s t
  else if (nearK B t).isSome then (lsGo (B.w + B.h + 1) B t s).map List.reverse
  else ltGo B s t

end StGilbert.Long
