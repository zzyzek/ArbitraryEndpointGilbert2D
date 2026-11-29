/-
SPDX-License-Identifier: CC0-1.0
Dedicated to the public domain under CC0 1.0 Universal.
-/
import StGilbert.OneSound

/-!
# One interior end: look-ahead

`laO n w h π x c1 c2` follows the Z rules from the Z job on the origin box
`w × h` (port colours `c1` on the right side, `c2` on the top side) to the
end of its chain: a split with pairing H or V, or a leaf (with the table
answer). It is used in the completeness proof only. The rule choices do not
depend on the port colours (`laO_shape`); at a leaf the answer is a table
lookup at a position fixed by the geometry (`laO_leaf`).
-/

namespace StGilbert

/-- Terminal type of a Z chain. -/
inductive LA
  | H
  | V
  | leaf (ok : Bool)
  | bad
  deriving DecidableEq

def LA.flip : LA → LA
  | .H => .V
  | .V => .H
  | l => l

/-- Port cells of the origin box `w × h` from their colours. -/
def pR (w : ℕ) (c : ℕ) : Cell := pickC (w - 1, 0) (w - 1, 1) c
def pT (h : ℕ) (c : ℕ) : Cell := pickC (0, h - 1) (1, h - 1) c

def laRun (go : ℕ → ℕ → Cell → Cell → ℕ → ℕ → LA) (U V : ℕ) (pi x : Cell) (c1 c2 : ℕ) : ZStep → LA
  | .hsplit _ => .H
  | .vsplit _ => .V
  | .zoom c r => go c r pi x c1 c2
  | .vpeel c => go c V pi x c1 c2
  | .hpeel r => go U r pi x c1 c2

def laCan (go : ℕ → ℕ → Cell → Cell → ℕ → ℕ → LA) (U V : ℕ) (pi x : Cell) (c1 c2 : ℕ) : LA :=
  if zLeaf U V then .leaf (zLeafT true U V pi x (pR U c1) (pT V c2)).isSome
  else match zPlan U V x with
    | some s => laRun go U V pi x c1 c2 s
    | none => .bad

/-- Look-ahead of the Z job on the origin box `w × h` with port colours `c1`
(right side) and `c2` (top side). -/
def laO : ℕ → ℕ → ℕ → Cell → Cell → ℕ → ℕ → LA
  | 0, _, _, _, _, _, _ => .bad
  | n + 1, w, h, pi, x, c1, c2 =>
    if w < h then (laCan (laO n) h w pi.swap x.swap c2 c1).flip
    else laCan (laO n) w h pi x c1 c2

/-- Shape of a look-ahead value (the colour bit only changes `leaf ok`). -/
def LA.shape : LA → ℕ
  | .H => 0
  | .V => 1
  | .leaf _ => 2
  | .bad => 3

theorem LA.shape_flip_congr {l l' : LA} (h : l.shape = l'.shape) : l.flip.shape = l'.flip.shape := by
  cases l <;> cases l' <;> simp_all [LA.shape, LA.flip]

theorem laCan_shape {go : ℕ → ℕ → Cell → Cell → ℕ → ℕ → LA}
    (hgo : ∀ w h pi x c1 c2 d1 d2, (go w h pi x c1 c2).shape = (go w h pi x d1 d2).shape)
    (U V : ℕ) (pi x : Cell) (c1 c2 d1 d2 : ℕ) :
    (laCan go U V pi x c1 c2).shape = (laCan go U V pi x d1 d2).shape := by
  unfold laCan
  split_ifs
  · rfl
  · cases zPlan U V x with
    | none => rfl
    | some s => cases s <;> simp only [laRun] <;> exact hgo _ _ _ _ _ _ _ _

theorem laO_shape : ∀ (n w h : ℕ) (pi x : Cell) (c1 c2 d1 d2 : ℕ),
    (laO n w h pi x c1 c2).shape = (laO n w h pi x d1 d2).shape
  | 0, _, _, _, _, _, _, _, _ => rfl
  | n + 1, w, h, pi, x, c1, c2, d1, d2 => by
    unfold laO
    split_ifs
    · exact LA.shape_flip_congr (laCan_shape (laO_shape n) _ _ _ _ _ _ _ _)
    · exact laCan_shape (laO_shape n) _ _ _ _ _ _ _ _

abbrev LKey := ℕ × ℕ × Cell × Cell × Bool

def lkFlip (k : LKey) : LKey := (k.1, k.2.1, k.2.2.1, k.2.2.2.1, !k.2.2.2.2)

def lkRun (go : ℕ → ℕ → Cell → Cell → Option LKey) (U V : ℕ) (pi x : Cell) : ZStep → Option LKey
  | .hsplit _ => none
  | .vsplit _ => none
  | .zoom c r => go c r pi x
  | .vpeel c => go c V pi x
  | .hpeel r => go U r pi x

def lkCan (go : ℕ → ℕ → Cell → Cell → Option LKey) (U V : ℕ) (pi x : Cell) : Option LKey :=
  if zLeaf U V then some (U, V, pi, x, false)
  else match zPlan U V x with
    | some s => lkRun go U V pi x s
    | none => none

/-- The leaf reached by a chain: canonical box, cells, and whether the port
roles are swapped. -/
def laKey : ℕ → ℕ → ℕ → Cell → Cell → Option LKey
  | 0, _, _, _, _ => none
  | n + 1, w, h, pi, x =>
    if w < h then (lkCan (laKey n) h w pi.swap x.swap).map lkFlip
    else lkCan (laKey n) w h pi x

/-- What a leaf look-ahead means. -/
def LeafAt (k : LKey) (c1 c2 : ℕ) (ok : Bool) : Prop :=
  ok = (zLeafT true k.1 k.2.1 k.2.2.1 k.2.2.2.1 (pR k.1 (if k.2.2.2.2 then c2 else c1))
    (pT k.2.1 (if k.2.2.2.2 then c1 else c2))).isSome

theorem LeafAt_flip {k : LKey} {c1 c2 : ℕ} {ok : Bool} (h : LeafAt k c2 c1 ok) : LeafAt (lkFlip k) c1 c2 ok := by
  obtain ⟨U, V, p, y, σ⟩ := k
  cases σ <;> simpa [LeafAt, lkFlip] using h

theorem laCan_leaf {go : ℕ → ℕ → Cell → Cell → ℕ → ℕ → LA} {gk : ℕ → ℕ → Cell → Cell → Option LKey}
    (hgo : ∀ w h pi x c1 c2 ok, go w h pi x c1 c2 = .leaf ok → ∃ k, gk w h pi x = some k ∧ LeafAt k c1 c2 ok)
    {U V : ℕ} {pi x : Cell} {c1 c2 : ℕ} {ok : Bool} (h : laCan go U V pi x c1 c2 = .leaf ok) :
    ∃ k, lkCan gk U V pi x = some k ∧ LeafAt k c1 c2 ok := by
  unfold laCan at h
  unfold lkCan
  split_ifs at h ⊢ with hz
  · simp only [LA.leaf.injEq] at h
    exact ⟨_, rfl, by simp [LeafAt, h]⟩
  · cases hp : zPlan U V x with
    | none => rw [hp] at h; cases h
    | some s =>
      rw [hp] at h
      cases s <;> simp only [laRun] at h <;> simp only [lkRun] <;> first | cases h | exact hgo _ _ _ _ _ _ _ h

theorem laO_leaf : ∀ (n w h : ℕ) (pi x : Cell) (c1 c2 : ℕ) (ok : Bool),
    laO n w h pi x c1 c2 = .leaf ok → ∃ k, laKey n w h pi x = some k ∧ LeafAt k c1 c2 ok
  | 0, _, _, _, _, _, _, _, h => by simp [laO] at h
  | n + 1, w, h, pi, x, c1, c2, ok, hl => by
    unfold laO at hl
    unfold laKey
    split_ifs at hl ⊢ with hw
    · have hl' : laCan (laO n) h w pi.swap x.swap c2 c1 = .leaf ok := by
        cases h' : laCan (laO n) h w pi.swap x.swap c2 c1 <;> simp_all [LA.flip]
      obtain ⟨k, hk, hok⟩ := laCan_leaf (laO_leaf n) hl'
      exact ⟨lkFlip k, by simp [hk], LeafAt_flip hok⟩
    · exact laCan_leaf (laO_leaf n) hl

/-! ## Geometric invariant of a Z job, and the chain lemmas -/

/-- Geometry of a Z job on the origin box `w × h`: shape, even area, `π` next
to `(0,0)`, `x` off `π` and the four candidate port cells, and `π = (0,0)`
when `π`, `x` have the same colour. -/
def ZGeo (w h : ℕ) (pi x : Cell) : Prop :=
  ShapeOK (boxO w h) ∧ evenB (boxO w h) ∧ pi.1 + pi.2 ≤ 1 ∧ x.1 < w ∧ x.2 < h ∧ x ≠ pi ∧
    x ≠ (w - 1, 0) ∧ x ≠ (w - 1, 1) ∧ x ≠ (0, h - 1) ∧ x ≠ (1, h - 1) ∧ (col x = col pi → pi = (0, 0))

theorem ZGeo.swap {w h : ℕ} {pi x : Cell} (g : ZGeo w h pi x) : ZGeo h w pi.swap x.swap := by
  obtain ⟨⟨s1, s2, s3, s4⟩, he, hp, hx1, hx2, hne, h1, h2, h3, h4, hc⟩ := g
  obtain ⟨p1, p2⟩ := pi
  obtain ⟨a, b⟩ := x
  simp only [boxO, evenB, col, ne_eq, Prod.mk.injEq] at *
  refine ⟨⟨s2, s1, s4, s3⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [boxO, evenB, col, Prod.swap_prod_mk, ne_eq, Prod.mk.injEq] <;>
    first | (rw [Nat.mul_comm]; exact he) | omega

theorem zValid_shape {U V : ℕ} {x : Cell} {s : ZStep} (hv : zValid U V x s) :
    match s with
    | .zoom c r => ShapeOK (boxO c r) ∧ c + r + 4 ≤ U + V
    | .vpeel c => ShapeOK (boxO c V) ∧ c + V + 4 ≤ U + V
    | .hpeel r => ShapeOK (boxO U r) ∧ U + r + 4 ≤ U + V
    | _ => True := by
  cases s <;> simp only [zValid, ShapeOK, boxO] at hv ⊢ <;> omega

theorem ZGeo.child {U V : ℕ} {pi x : Cell} {s : ZStep} (g : ZGeo U V pi x) (hv : zValid U V x s) :
    match s with
    | .zoom c r => ZGeo c r pi x
    | .vpeel c => ZGeo c V pi x
    | .hpeel r => ZGeo U r pi x
    | _ => True := by
  obtain ⟨⟨s1, s2, s3, s4⟩, he, hp, hx1, hx2, hne, h1, h2, h3, h4, hc⟩ := g
  cases s with
  | hsplit r => trivial
  | vsplit c => trivial
  | zoom c r =>
    simp only [zValid] at hv
    obtain ⟨-, ha, hb, hs, -, -, he', -, -, k1, k2, k3, k4⟩ := hv
    exact ⟨hs, he', hp, ha, hb, hne, k1, k2, k3, k4, hc⟩
  | vpeel c =>
    simp only [zValid] at hv
    obtain ⟨ha, hs, -, he', -, k1, k2⟩ := hv
    exact ⟨hs, he', hp, ha, hx2, hne, k1, k2, h3, h4, hc⟩
  | hpeel r =>
    simp only [zValid] at hv
    obtain ⟨-, hb, hs, -, he', -, k3, k4⟩ := hv
    exact ⟨hs, he', hp, hx1, hb, hne, h1, h2, k3, k4, hc⟩

end StGilbert
