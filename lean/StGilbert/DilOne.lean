/-
SPDX-License-Identifier: CC0-1.0
Dedicated to the public domain under CC0 1.0 Universal.
-/
import StGilbert.DilGen
import StGilbert.RunsOne

/-!
# Dilation of the one-interior construction (Euclidean)

Every path `onePath` returns satisfies `DS P`:
* every prefix `S` has `d2sq(ends) ≤ 27 · |S|`;
* every segment `S` has `d2sq(ends) ≤ 44 · |S|`.

First Z paths satisfy `DZ1 P`: `PreB 27`, `SufB 15`, end-to-end `SegLE 10`,
and `SegB 44`. Second Z paths satisfy `DZ2 P`: `PreB 27` and `SegB 44`.
-/

namespace StGilbert

theorem isChain_append_of {P Q : List Cell} {u v : Cell}
    (cP : P.IsChain Adj) (cQ : Q.IsChain Adj)
    (hu : P.getLast? = some u) (hv : Q.head? = some v) (huv : Adj u v) :
    (P ++ Q).IsChain Adj :=
  List.isChain_append.2 ⟨cP, cQ, fun a ha b hb => by
    rw [ha] at hu; rw [hb] at hv
    cases hu; cases hv; exact huv⟩

theorem d2sq_fto {B : Box} {k : Bool × Bool} {sw : Bool} {p q : Cell}
    (hp : (boxO (fU B sw) (fV B sw)).mem p) (hq : (boxO (fU B sw) (fV B sw)).mem q) :
    d2sq (fto B k sw p) (fto B k sw q) = d2sq p q := by
  obtain ⟨k1, k2⟩ := k
  obtain ⟨px, py⟩ := p
  obtain ⟨qx, qy⟩ := q
  simp only [boxO, Box.mem, fU, fV] at hp hq
  unfold d2sq
  have hpair :
      (dx (fto B (k1, k2) sw (px, py)) (fto B (k1, k2) sw (qx, qy)) = dx (px, py) (qx, qy) ∧
       dy (fto B (k1, k2) sw (px, py)) (fto B (k1, k2) sw (qx, qy)) = dy (px, py) (qx, qy)) ∨
      (dx (fto B (k1, k2) sw (px, py)) (fto B (k1, k2) sw (qx, qy)) = dy (px, py) (qx, qy) ∧
       dy (fto B (k1, k2) sw (px, py)) (fto B (k1, k2) sw (qx, qy)) = dx (px, py) (qx, qy)) := by
    unfold fto dx dy
    cases k1 <;> cases k2 <;> cases sw <;>
      simp only [Bool.cond_true, Bool.cond_false, ↓reduceIte, Bool.false_eq_true] at hp hq ⊢ <;>
      omega
  rcases hpair with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · rw [e1, e2]
  · rw [e1, e2, Nat.add_comm]

theorem d1_fto {B : Box} {k : Bool × Bool} {sw : Bool} {p q : Cell}
    (hp : (boxO (fU B sw) (fV B sw)).mem p) (hq : (boxO (fU B sw) (fV B sw)).mem q) :
    d1 (fto B k sw p) (fto B k sw q) = d1 p q := by
  obtain ⟨k1, k2⟩ := k
  obtain ⟨px, py⟩ := p
  obtain ⟨qx, qy⟩ := q
  simp only [boxO, Box.mem, fU, fV] at hp hq
  unfold fto d1 dx dy
  cases k1 <;> cases k2 <;> cases sw <;>
    simp only [Bool.cond_true, Bool.cond_false, ↓reduceIte, Bool.false_eq_true] at hp hq ⊢ <;>
    omega

/-- The facts of a corner job. -/
theorem cGo_dil {B : Box} {a b : Cell} {P : List Cell} (h : cGo B a b = some P) :
    DilInv P ∧ Diam2LE 10 3 P ∧ P.length = B.w * B.h ∧ ShapeOK B := by
  unfold cGo at h
  split_ifs at h with hi
  cases h
  have hc := stPath_cover hi
  exact ⟨stPath_dil hi, diam2_box hc hi.1, cover_length hc, hi.1⟩

/-! ## Piece bounds and compositions -/

/-- Bounds of S paths (start at `π`). -/
def DS (P : List Cell) : Prop := PreB 27 P ∧ SegB 44 P

/-- Bounds of first Z paths (from `π` to a port). -/
def DZ1 (P : List Cell) : Prop := PreB 27 P ∧ SufB 15 P ∧ SegLE 10 P ∧ SegB 44 P

/-- Bounds of second Z paths (from a port to `x`). -/
def DZ2 (P : List Cell) : Prop := PreB 27 P ∧ SegB 44 P

/-- A corner job. -/
structure Corner (P : List Cell) : Prop where
  dil : DilInv P
  fat : Diam2LE 10 3 P
  ne : P ≠ []
  ch : P.IsChain Adj

theorem Corner.reverse {P : List Cell} (h : Corner P) : Corner P.reverse :=
  ⟨h.dil.reverse, h.fat.reverse, by simpa using h.ne,
    List.isChain_reverse.2 (h.ch.imp fun _ _ a => a.symm)⟩

theorem Corner.pre {P : List Cell} (h : Corner P) : PreB 15 P := h.dil.preB
theorem Corner.suf {P : List Cell} (h : Corner P) : SufB 15 P := h.dil.sufB
theorem Corner.seg {P : List Cell} (h : Corner P) : SegB 32 P := h.dil.segB
theorem Corner.endB {P : List Cell} (h : Corner P) : SegLE 10 P := h.fat.endLE (by norm_num) (by norm_num)
theorem Corner.endB4 {P : List Cell} (h : Corner P) : SegLE 4 P := h.fat.endLE (by norm_num) (by norm_num)
theorem Corner.z1 {P : List Cell} (h : Corner P) : DZ1 P :=
  ⟨h.pre.mono (by norm_num), h.suf, h.endB, h.seg.mono (by norm_num)⟩
theorem Corner.z2 {P : List Cell} (h : Corner P) : DZ2 P :=
  ⟨h.pre.mono (by norm_num), h.seg.mono (by norm_num)⟩

theorem cGo_corner {B : Box} {a b : Cell} {P : List Cell} (h : cGo B a b = some P) : Corner P := by
  obtain ⟨d, f, -, -⟩ := cGo_dil h
  obtain ⟨hne, hch, -⟩ := cover1_facts (cGo_sound h)
  exact ⟨d, f, hne, hch⟩

/-! ## Box ratio inequalities -/

/-- For `sSep` (`U ≤ 4c`, `ShapeOK(c, V)`, `ShapeOK(U-c, V)`): `U² + V² ≤ 27 c V`. -/
theorem box_ratio_sep {U V c : ℕ} (hU4 : U ≤ 4 * c) (h1 : c ≤ 3 * V) (h2 : V ≤ 3 * c)
    (h3 : U - c ≤ 3 * V) (hcU : c ≤ U) : U ^ 2 + V ^ 2 ≤ 27 * (c * V) := by
  have hU6 : U ≤ 6 * V := by omega
  have hU2 : U ^ 2 ≤ 24 * (c * V) := by
    calc U ^ 2 = U * U := by ring
      _ ≤ (4 * c) * (6 * V) := Nat.mul_le_mul hU4 hU6
      _ = 24 * (c * V) := by ring
  have hV2 : V ^ 2 ≤ 3 * (c * V) := by
    calc V ^ 2 = V * V := by ring
      _ ≤ (3 * c) * V := Nat.mul_le_mul_right V h2
      _ = 3 * (c * V) := by ring
  omega

/-- For `zoom` / `lsplit` right piece `PR = (U - c) × V`: `U² + V² ≤ 10 (U - c) V`. -/
theorem box_ratio_zoomR {U V c r : ℕ} (h3c : 3 * c ≤ 2 * U) (hcU : c ≤ U) (hrV : r ≤ V)
    (hcr : c ≤ 3 * r) (hcvr : c ≤ 3 * (V - r)) (h1 : U - c ≤ 3 * V) (h2 : V ≤ 3 * (U - c)) :
    U ^ 2 + V ^ 2 ≤ 10 * ((U - c) * V) := by
  set z := U - c
  have hU : U = c + z := by omega
  have hcz : c ≤ 2 * z := by omega
  have hcV : 2 * c ≤ 3 * V := by omega
  have hzv := euclid_sq_le_ten_thirds h1 h2
  have hc2 : 2 * c ^ 2 ≤ 6 * (z * V) := by
    calc 2 * c ^ 2 = c * (2 * c) := by ring
      _ ≤ (2 * z) * (3 * V) := Nat.mul_le_mul hcz hcV
      _ = 6 * (z * V) := by ring
  have h2cz : 2 * c * z ≤ 3 * (z * V) := by
    calc 2 * c * z = (2 * c) * z := by ring
      _ ≤ (3 * V) * z := Nat.mul_le_mul_right z hcV
      _ = 3 * (z * V) := by ring
  rw [hU]
  have hexp : (c + z) ^ 2 + V ^ 2 = c ^ 2 + 2 * c * z + (z ^ 2 + V ^ 2) := by ring
  omega

/-- For `sZoom` top-left piece `PT = c × (V - r)`: `U² + V² ≤ 30 c (V - r)`. -/
theorem box_ratio_zoomT {U V c r : ℕ} (hU3c : U ≤ 3 * c) (h3r : 3 * r ≤ 2 * V) (hrV : r ≤ V)
    (h1 : c ≤ 3 * (V - r)) (h2 : V - r ≤ 3 * c) :
    U ^ 2 + V ^ 2 ≤ 30 * (c * (V - r)) := by
  have hV3 : V ≤ 3 * (V - r) := by omega
  have hcv := euclid_sq_le_ten_thirds h1 h2
  have hU2 : U ^ 2 ≤ 9 * c ^ 2 := by
    calc U ^ 2 ≤ (3 * c) ^ 2 := Nat.pow_le_pow_left hU3c 2
      _ = 9 * c ^ 2 := by ring
  have hV2 : V ^ 2 ≤ 9 * (V - r) ^ 2 := by
    calc V ^ 2 ≤ (3 * (V - r)) ^ 2 := Nat.pow_le_pow_left hV3 2
      _ = 9 * (V - r) ^ 2 := by ring
  omega

/-- For `zZoom` left column `c × V` with `V ≤ U`, `2U ≤ 3V`, `c ∈ midR U`, `r ∈ midR V`:
`c² + V² ≤ 10 c (V - r)`. -/
theorem box_ratio_zcol {U V c r : ℕ} (hVU : V ≤ U) (h2U : 2 * U ≤ 3 * V)
    (hU3c : U ≤ 3 * c) (h3c : 3 * c ≤ 2 * U) (h3r : 3 * r ≤ 2 * V) (hrV : r ≤ V) :
    c ^ 2 + V ^ 2 ≤ 10 * (c * (V - r)) := by
  have h1 : c ≤ 3 * V := by omega
  have h2 : V ≤ 3 * c := by omega
  have hcv := euclid_sq_le_ten_thirds h1 h2
  have hV3 : V ≤ 3 * (V - r) := by omega
  have h3 : c * V ≤ 3 * (c * (V - r)) := by
    rw [Nat.mul_left_comm]; exact Nat.mul_le_mul_left c hV3
  omega

/-- For `sUturn` right piece `PR = (U - c) × V`: `U² + V² ≤ 12 (U - c) V`. -/
theorem box_ratio_uturn {U V c : ℕ} (hc8 : c ≤ 8) (hV4 : 4 ≤ V) (hz4 : 4 ≤ U - c) (hcU : c ≤ U)
    (h1 : U - c ≤ 3 * V) (h2 : V ≤ 3 * (U - c)) :
    U ^ 2 + V ^ 2 ≤ 12 * ((U - c) * V) := by
  set z := U - c
  have hU : U = c + z := by omega
  have hzv := euclid_sq_le_ten_thirds h1 h2
  have hc2V : c ≤ 2 * V := by omega
  have hc2z : c ≤ 2 * z := by omega
  have hc2 : c ^ 2 ≤ 4 * (z * V) := by
    calc c ^ 2 = c * c := by ring
      _ ≤ (2 * z) * (2 * V) := Nat.mul_le_mul hc2z hc2V
      _ = 4 * (z * V) := by ring
  have h2cz : 2 * c * z ≤ 4 * (z * V) := by
    calc 2 * c * z ≤ 2 * (2 * V) * z := Nat.mul_le_mul_right z (Nat.mul_le_mul_left 2 hc2V)
      _ = 4 * (z * V) := by ring
  rw [hU]
  have hexp : (c + z) ^ 2 + V ^ 2 = c ^ 2 + 2 * c * z + (z ^ 2 + V ^ 2) := by ring
  omega

/-- For `zVpeel` / `zHpeel` under `ShapeOK(U, V)`: `U² + V² ≤ 10 (U - c) V`. -/
theorem box_ratio_peel {U V c : ℕ} (h1 : U ≤ 3 * V) (h2 : V ≤ 3 * U) (h3c : 3 * c ≤ 2 * U)
    (hcU : c ≤ U) : U ^ 2 + V ^ 2 ≤ 10 * ((U - c) * V) := by
  have hUV := euclid_sq_le_ten_thirds h1 h2
  have h3 : U * V ≤ 3 * ((U - c) * V) := by
    rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right V (by omega)
  omega

/-! ## Candidate cut bounds -/

def SCandOK (U V : ℕ) : SStep → Prop
  | .sep c _ => U ≤ 4 * c ∧ 4 * c ≤ 3 * U
  | .zoom c r => U ≤ 3 * c ∧ 3 * c ≤ 2 * U ∧ V ≤ 3 * r ∧ 3 * r ≤ 2 * V
  | .lsplit c r _ _ => U ≤ 3 * c ∧ 3 * c ≤ 2 * U ∧ V ≤ 3 * r ∧ 3 * r ≤ 2 * V
  | .uturn _ => True

def ZCandOK (U V : ℕ) : ZStep → Prop
  | .hsplit r => V ≤ 3 * r ∧ 3 * r ≤ 2 * V
  | .vsplit c => U ≤ 3 * c ∧ 3 * c ≤ 2 * U
  | .zoom c r => U ≤ 3 * c ∧ 3 * c ≤ 2 * U ∧ V ≤ 3 * r ∧ 3 * r ≤ 2 * V
  | .vpeel c => U ≤ 3 * c ∧ 3 * c ≤ 2 * U
  | .hpeel r => V ≤ 3 * r ∧ 3 * r ≤ 2 * V

theorem mem_midR_bounds {L c : ℕ} (h : c ∈ midR L) : L ≤ 3 * c ∧ 3 * c ≤ 2 * L := by
  unfold midR at h; simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at h; omega

theorem mem_halfR_bounds {L c : ℕ} (h : c ∈ halfR L) : L ≤ 4 * c ∧ 4 * c ≤ 3 * L := by
  unfold halfR at h; simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at h; omega

theorem mem_sCands_ok {U V : ℕ} {b : Bool} {s : SStep} (h : (b, s) ∈ sCands U V) :
    if b then SCandOK V U s else SCandOK U V s := by
  unfold sCands sepC zoomC lsplitC uturnC at h
  simp only [List.mem_append, List.mem_map, List.mem_flatMap, Prod.mk.injEq] at h
  rcases h with ((((((((⟨_, ⟨c, hc, _, _, rfl⟩, rfl, rfl⟩ | ⟨_, ⟨c, hc, _, _, rfl⟩, rfl, rfl⟩) |
    ⟨_, ⟨c, hc, r, hr, rfl⟩, rfl, rfl⟩) | ⟨_, ⟨c, hc, r, hr, rfl⟩, rfl, rfl⟩) |
    ⟨_, ⟨c, hc, r, hr, _, _, rfl⟩, rfl, rfl⟩) | ⟨_, ⟨c, hc, r, hr, _, _, rfl⟩, rfl, rfl⟩) |
    ⟨_, ⟨c, _, rfl⟩, rfl, rfl⟩) | ⟨_, ⟨c, _, rfl⟩, rfl, rfl⟩) |
    ⟨_, ⟨c, hc, _, _, rfl⟩, rfl, rfl⟩) | ⟨_, ⟨c, hc, _, _, rfl⟩, rfl, rfl⟩
  · have := mem_midR_bounds hc; simp only [SCandOK, Bool.false_eq_true, ↓reduceIte]; omega
  · have := mem_midR_bounds hc; simp only [SCandOK, ↓reduceIte]; omega
  · have := mem_midR_bounds hc; have := mem_midR_bounds hr
    simp only [SCandOK, Bool.false_eq_true, ↓reduceIte]; omega
  · have := mem_midR_bounds hc; have := mem_midR_bounds hr; simp only [SCandOK, ↓reduceIte]; omega
  · have := mem_midR_bounds hc; have := mem_midR_bounds hr
    simp only [SCandOK, Bool.false_eq_true, ↓reduceIte]; omega
  · have := mem_midR_bounds hc; have := mem_midR_bounds hr; simp only [SCandOK, ↓reduceIte]; omega
  · simp only [SCandOK, Bool.false_eq_true, ↓reduceIte]
  · simp only [SCandOK, ↓reduceIte]
  · have := mem_halfR_bounds hc; simp only [SCandOK, Bool.false_eq_true, ↓reduceIte]; omega
  · have := mem_halfR_bounds hc; simp only [SCandOK, ↓reduceIte]; omega

theorem mem_zCands_ok {U V : ℕ} {s : ZStep} (h : s ∈ zCands U V) : ZCandOK U V s := by
  unfold zCands at h
  simp only [List.mem_append, List.mem_map, List.mem_flatMap] at h
  rcases h with (((⟨r, hr, rfl⟩ | ⟨c, hc, rfl⟩) | ⟨c, hc, r, hr, rfl⟩) | ⟨c, hc, rfl⟩) | ⟨r, hr, rfl⟩
  · exact mem_midR_bounds hr
  · exact mem_midR_bounds hc
  · exact ⟨(mem_midR_bounds hc).1, (mem_midR_bounds hc).2, (mem_midR_bounds hr).1, (mem_midR_bounds hr).2⟩
  · exact mem_midR_bounds hc
  · exact mem_midR_bounds hr

/-! ## Z-piece join combinators -/

/-- Append a corner job to a first Z path when the box diameter is at most `10 |F|`. -/
theorem z1_xc_box {A F : List Cell} {u v : Cell} (hA : DZ1 A) (hF : Corner F)
    (hch : (A ++ F).IsChain Adj) (hu : A.getLast? = some u) (hv : F.head? = some v)
    (huv : Adj u v) (hbox : ∀ x ∈ A ++ F, ∀ y ∈ A ++ F, d2sq x y ≤ 10 * F.length) :
    DZ1 (A ++ F) :=
  ⟨pre_after_end hA.1 hA.2.2.1 hF.pre hch hu hv huv (by omega),
   suf_box_long hF.suf (fun x hx y hy => (hbox x hx y hy).trans (Nat.mul_le_mul_right _ (by norm_num))),
   fun x y hx hy => (hbox x (List.mem_of_mem_head? hx) y (List.mem_of_getLast? hy)).trans
     (Nat.mul_le_mul_left 10 (by simp only [List.length_append]; omega)),
   seg_join hA.2.2.2 (hF.seg.mono (by norm_num)) hA.2.1 hF.pre hch hu hv huv (by omega)⟩

/-- Prepend a corner job to a second Z path when the box diameter is at most `27 |F|`. -/
theorem z2_cx_box {F B : List Cell} {u v : Cell} (hF : Corner F) (hB : DZ2 B)
    (hch : (F ++ B).IsChain Adj) (hu : F.getLast? = some u) (hv : B.head? = some v)
    (huv : Adj u v) (hbox : ∀ x ∈ F ++ B, ∀ y ∈ F ++ B, d2sq x y ≤ 27 * F.length) :
    DZ2 (F ++ B) :=
  ⟨pre_box_long (hF.pre.mono (by norm_num)) hbox,
   seg_join (hF.seg.mono (by norm_num)) hB.2 hF.suf hB.1 hch hu hv huv (by omega)⟩

/-! ## Endpoints from covers -/

theorem cover1_ends {B : Box} {a b : Cell} {P : List Cell} (h : Cover B [(a, b)] [P]) :
    P.head? = some a ∧ P.getLast? = some b :=
  ⟨(List.forall₂_cons.1 h.1).1.1, (List.forall₂_cons.1 h.1).1.2.1⟩

theorem zcover_ends {Q : Box} {pi x e1 e2 : Cell} {z : ZRes} (h : ZCover Q pi x e1 e2 z) :
    z.1.head? = some pi ∧ z.1.getLast? = some (if z.2.2 then e2 else e1) ∧
      z.2.1.head? = some (if z.2.2 then e1 else e2) ∧ z.2.1.getLast? = some x := by
  unfold ZCover zJ at h
  have h1 := (List.forall₂_cons.1 h.1).1
  have h2 := (List.forall₂_cons.1 (List.forall₂_cons.1 h.1).2).1
  exact ⟨h1.1, h1.2.1, h2.1, h2.2.1⟩

theorem head?_reverse' {P : List Cell} {a : Cell} (h : P.getLast? = some a) : P.reverse.head? = some a := by
  rw [List.head?_reverse]; exact h

theorem getLast?_reverse' {P : List Cell} {a : Cell} (h : P.head? = some a) :
    P.reverse.getLast? = some a := by
  rw [List.getLast?_reverse]; exact h

theorem zLeaf_sq {U V : ℕ} (hl : zLeaf U V) : (U - 1) ^ 2 + (V - 1) ^ 2 ≤ 10 ^ 2 := by
  unfold zLeaf at hl
  have m1 := Nat.le_max_left U V
  have m2 := Nat.le_max_right U V
  rcases hl with hl | ⟨hmin, hmax⟩
  · have : (U - 1) ^ 2 + (V - 1) ^ 2 ≤ 6 ^ 2 + 6 ^ 2 :=
      Nat.add_le_add (Nat.pow_le_pow_left (by omega) 2) (Nat.pow_le_pow_left (by omega) 2)
    omega
  · rcases Nat.le_total U V with e | e
    · have : U ≤ 7 := by rw [Nat.min_eq_left e] at hmin; exact hmin
      have : (U - 1) ^ 2 + (V - 1) ^ 2 ≤ 6 ^ 2 + 7 ^ 2 :=
        Nat.add_le_add (Nat.pow_le_pow_left (by omega) 2) (Nat.pow_le_pow_left (by omega) 2)
      omega
    · have : V ≤ 7 := by rw [Nat.min_eq_right e] at hmin; exact hmin
      have : (U - 1) ^ 2 + (V - 1) ^ 2 ≤ 7 ^ 2 + 6 ^ 2 :=
        Nat.add_le_add (Nat.pow_le_pow_left (by omega) 2) (Nat.pow_le_pow_left (by omega) 2)
      omega

theorem sLeaf_sq {U V : ℕ} (hl : sLeaf U V) : (U - 1) ^ 2 + (V - 1) ^ 2 ≤ 10 ^ 2 := by
  unfold sLeaf at hl
  have m1 := Nat.le_max_left U V
  have m2 := Nat.le_max_right U V
  rcases hl with hl | ⟨hmax, hmin⟩
  · have : (U - 1) ^ 2 + (V - 1) ^ 2 ≤ 6 ^ 2 + 6 ^ 2 :=
      Nat.add_le_add (Nat.pow_le_pow_left (by omega) 2) (Nat.pow_le_pow_left (by omega) 2)
    omega
  · rcases Nat.le_total U V with e | e
    · have : U ≤ 7 := by rw [Nat.min_eq_left e] at hmin; exact hmin
      have : (U - 1) ^ 2 + (V - 1) ^ 2 ≤ 6 ^ 2 + 8 ^ 2 :=
        Nat.add_le_add (Nat.pow_le_pow_left (by omega) 2) (Nat.pow_le_pow_left (by omega) 2)
      omega
    · have : V ≤ 7 := by rw [Nat.min_eq_right e] at hmin; exact hmin
      have : (U - 1) ^ 2 + (V - 1) ^ 2 ≤ 8 ^ 2 + 6 ^ 2 :=
        Nat.add_le_add (Nat.pow_le_pow_left (by omega) 2) (Nat.pow_le_pow_left (by omega) 2)
      omega

/-! ## S steps -/

def GoodSD (go : Box → Cell → Cell → Option (List Cell)) : Prop :=
  ∀ B pi x P, go B pi x = some P → DS P

def GoodZD (goZ : Box → Cell → Cell → Cell → Cell → Option ZRes) : Prop :=
  ∀ Q pi x e1 e2 z, ShapeOK Q → goZ Q pi x e1 e2 = some z → DZ1 z.1 ∧ DZ2 z.2.1

section
variable {go : Box → Cell → Cell → Option (List Cell)}
  {goZ : Box → Cell → Cell → Cell → Cell → Option ZRes}

theorem sZoomBit_dil (hz : GoodZ goZ) (hzd : GoodZD goZ) {U V : ℕ} {pi x : Cell} {c r a : ℕ}
    {P : List Cell} (sq : ShapeOK ⟨0, 0, c, r⟩) (s1 : ShapeOK ⟨c, 0, U - c, V⟩)
    (s2 : ShapeOK ⟨0, r, c, V - r⟩)
    (hcut : U ≤ 3 * c ∧ 3 * c ≤ 2 * U ∧ V ≤ 3 * r ∧ 3 * r ≤ 2 * V)
    (h : sZoomBit goZ U V pi x c r a = some P) : DS P := by
  have sq' := sq; have s1' := s1; have s2' := s2
  unfold ShapeOK at sq' s1' s2'
  simp only at sq' s1' s2'
  have hcov := sZoomBit_sound hz (by omega) (by omega) (by omega) (by omega) h
  obtain ⟨-, hch, hmem⟩ := cover1_facts hcov
  unfold sZoomBit at h
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨PR, hPR, PT, hPT, z, hzz, rfl⟩ := h
  have kR := cGo_corner hPR
  have kT := cGo_corner hPT
  obtain ⟨eR1, eR2⟩ := cover1_ends (cGo_sound hPR)
  obtain ⟨eT1, eT2⟩ := cover1_ends (cGo_sound hPT)
  have lR := (cGo_dil hPR).2.2.1
  have lT := (cGo_dil hPT).2.2.1
  have cz := hz _ _ _ _ _ _ hzz
  obtain ⟨-, ez2, ez3, -⟩ := zcover_ends cz
  obtain ⟨d1, d2⟩ := hzd _ _ _ _ _ _ sq hzz
  simp only at lR lT
  have hratR : U ^ 2 + V ^ 2 ≤ 10 * PR.length := by
    rw [lR]; exact box_ratio_zoomR hcut.2.1 (by omega) (by omega) sq'.2.2.1 s2'.2.2.1 s1'.2.2.1 s1'.2.2.2
  have hratT : U ^ 2 + V ^ 2 ≤ 30 * PT.length := by
    rw [lT]; exact box_ratio_zoomT hcut.1 hcut.2.2.2 (by omega) s2'.2.2.1 s2'.2.2.2
  have aG1 : Adj (c - 1, (zbG1 c a).2) (zbG1 c a) := by unfold zbG1; exact adj_pickC_left (by omega)
  have aG2 : Adj (c - 1, (zbG2 U V c a).2) (zbG2 U V c a) := by unfold zbG2; exact adj_pickC_left (by omega)
  have aH2 : Adj (zbH2 U V c r a) ((zbH2 U V c r a).1, r - 1) := by
    unfold zbH2; exact adj_pickC_down (by omega)
  cases hzt : z.2.2
  · simp only [hzt, Bool.false_eq_true, ↓reduceIte] at ez2 ez3 hch hmem ⊢
    have hboxR : ∀ p ∈ z.1 ++ PR ++ PT ++ z.2.1, ∀ q ∈ z.1 ++ PR ++ PT ++ z.2.1,
        d2sq p q ≤ 10 * PR.length := fun p hp q hq =>
      (d2sq_box_wh (hmem p hp) (hmem q hq)).trans hratR
    have hboxT : ∀ p ∈ z.1 ++ PR ++ PT ++ z.2.1, ∀ q ∈ z.1 ++ PR ++ PT ++ z.2.1,
        d2sq p q ≤ 30 * PT.length := fun p hp q hq =>
      (d2sq_box_wh (hmem p hp) (hmem q hq)).trans hratT
    have hch1 : (z.1 ++ PR).IsChain Adj :=
      (List.isChain_append.1 (List.isChain_append.1 hch).1).1
    have hpre1 : PreB 27 (z.1 ++ PR) :=
      pre_after_end d1.1 d1.2.2.1 kR.pre hch1 ez2 eR1 aG1 (by omega)
    have hpre : PreB 27 (z.1 ++ PR ++ PT ++ z.2.1) := by
      rw [List.append_assoc (z.1 ++ PR)]
      refine pre_box_long hpre1 fun p hp q hq => ?_
      have := hboxR p (by simpa [List.append_assoc] using hp) q (by simpa [List.append_assoc] using hq)
      simp only [List.length_append]; omega
    have hseg : SegB 44 (z.1 ++ PR ++ PT ++ z.2.1) :=
      seg_join4_box d1.2.2.2 (kR.seg.mono (by norm_num)) (kT.seg.mono (by norm_num)) d2.2
        d1.2.1 kR.pre kR.suf kT.pre kT.suf d2.1 hch ez2 eR1 aG1 eR2 eT1 aG2.symm eT2 ez3 aH2
        (by omega) (by omega) (by omega)
        (fun p hp q hq => (hboxR p hp q hq).trans (Nat.mul_le_mul_right _ (by norm_num)))
        (fun p hp q hq => (hboxT p hp q hq).trans (Nat.mul_le_mul_right _ (by norm_num)))
    exact ⟨hpre, hseg⟩
  · simp only [hzt, ↓reduceIte] at ez2 ez3 hch hmem ⊢
    have hboxR : ∀ p ∈ z.1 ++ PT.reverse ++ PR.reverse ++ z.2.1,
        ∀ q ∈ z.1 ++ PT.reverse ++ PR.reverse ++ z.2.1, d2sq p q ≤ 10 * PR.reverse.length :=
      fun p hp q hq => by rw [List.length_reverse]; exact (d2sq_box_wh (hmem p hp) (hmem q hq)).trans hratR
    have hboxT : ∀ p ∈ z.1 ++ PT.reverse ++ PR.reverse ++ z.2.1,
        ∀ q ∈ z.1 ++ PT.reverse ++ PR.reverse ++ z.2.1, d2sq p q ≤ 30 * PT.reverse.length :=
      fun p hp q hq => by rw [List.length_reverse]; exact (d2sq_box_wh (hmem p hp) (hmem q hq)).trans hratT
    have hch12 : (z.1 ++ PT.reverse ++ PR.reverse).IsChain Adj := (List.isChain_append.1 hch).1
    have hpre12 : PreB 27 (z.1 ++ PT.reverse ++ PR.reverse) :=
      pre_szoom_true d1.1 d1.2.2.1 kT.reverse.pre kT.reverse.fat kR.reverse.pre hch12
        ez2 (head?_reverse' eT2) aH2.symm (getLast?_reverse' eT1) (head?_reverse' eR2) aG2
        (fun p hp q hq => hboxT p (List.mem_append_left _ hp) q (List.mem_append_left _ hq))
    have hpre : PreB 27 (z.1 ++ PT.reverse ++ PR.reverse ++ z.2.1) :=
      pre_box_long hpre12 fun p hp q hq => by
        have := hboxR p hp q hq
        simp only [List.length_append]; omega
    have hseg : SegB 44 (z.1 ++ PT.reverse ++ PR.reverse ++ z.2.1) :=
      seg_join4_box d1.2.2.2 (kT.reverse.seg.mono (by norm_num)) (kR.reverse.seg.mono (by norm_num)) d2.2
        d1.2.1 kT.reverse.pre kT.reverse.suf kR.reverse.pre kR.reverse.suf d2.1 hch
        ez2 (head?_reverse' eT2) aH2.symm (getLast?_reverse' eT1) (head?_reverse' eR2) aG2
        (getLast?_reverse' eR1) ez3 aG1.symm
        (by omega) (by omega) (by omega)
        (fun p hp q hq => (hboxT p hp q hq).trans (Nat.mul_le_mul_right _ (by norm_num)))
        (fun p hp q hq => (hboxR p hp q hq).trans (Nat.mul_le_mul_right _ (by norm_num)))
    exact ⟨hpre, hseg⟩

theorem sUturnBit_dil {U V : ℕ} {pi x : Cell} {c a : ℕ} {P : List Cell} (hl : zLeaf c V)
    (s0 : ShapeOK ⟨0, 0, c, V⟩) (s1 : ShapeOK ⟨c, 0, U - c, V⟩)
    (h : sUturnBit U V pi x c a = some P) : DS P := by
  unfold ShapeOK at s0 s1
  simp only at s0 s1
  have hcov := sUturnBit_sound (by omega) (by omega) h
  obtain ⟨-, hch, hmem⟩ := cover1_facts hcov
  unfold sUturnBit at h
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨PR, hPR, z, hzz, rfl⟩ := h
  have kR := cGo_corner hPR
  obtain ⟨eR1, eR2⟩ := cover1_ends (cGo_sound hPR)
  have lR := (cGo_dil hPR).2.2.1
  have cz := zLeafT_sound hzz
  obtain ⟨-, ez2, ez3, -⟩ := zcover_ends cz
  obtain ⟨-, -, c1, c2, m1, m2⟩ := zcover_facts cz
  simp only at lR
  have hK := zLeaf_sq hl
  have g1 : SegB 10 z.1 := segB_box_euclid c1 m1 hK
  have g2 : SegB 10 z.2.1 := segB_box_euclid c2 m2 hK
  have hc8 : c ≤ 8 := by
    unfold zLeaf at hl
    have := Nat.le_max_left c V
    rcases hl with hl | ⟨-, hl⟩ <;> omega
  have hrat : U ^ 2 + V ^ 2 ≤ 12 * PR.length := by
    rw [lR]; exact box_ratio_uturn hc8 s0.2.1 s1.1 (by omega) s1.2.2.1 s1.2.2.2
  have aG1 : Adj (c - 1, (zbG1 c a).2) (zbG1 c a) := by unfold zbG1; exact adj_pickC_left (by omega)
  have aG2 : Adj (c - 1, (zbG2 U V c a).2) (zbG2 U V c a) := by unfold zbG2; exact adj_pickC_left (by omega)
  cases hzt : z.2.2
  · simp only [hzt, Bool.false_eq_true, ↓reduceIte] at ez2 ez3 hch hmem ⊢
    have hbox : ∀ p ∈ z.1 ++ PR ++ z.2.1, ∀ q ∈ z.1 ++ PR ++ z.2.1, d2sq p q ≤ 12 * PR.length :=
      fun p hp q hq => (d2sq_box_wh (hmem p hp) (hmem q hq)).trans hrat
    have hpre1 : PreB 27 (z.1 ++ PR) :=
      pre_after_end (g1.pre.mono (by norm_num)) (g1 z.1 (List.infix_refl _)) kR.pre
        (List.isChain_append.1 hch).1 ez2 eR1 aG1 (by omega)
    exact ⟨pre_box_long hpre1 fun p hp q hq => by
        have := hbox p hp q hq; simp only [List.length_append]; omega,
      seg_join3_box (g1.mono (by norm_num)) (kR.seg.mono (by norm_num)) (g2.mono (by norm_num))
        g1.suf kR.pre kR.suf g2.pre hch ez2 eR1 aG1 eR2 ez3 aG2.symm (by omega) (by omega)
        (fun p hp q hq => (hbox p hp q hq).trans (Nat.mul_le_mul_right _ (by norm_num)))⟩
  · simp only [hzt, ↓reduceIte] at ez2 ez3 hch hmem ⊢
    have hbox : ∀ p ∈ z.1 ++ PR.reverse ++ z.2.1, ∀ q ∈ z.1 ++ PR.reverse ++ z.2.1,
        d2sq p q ≤ 12 * PR.reverse.length := fun p hp q hq => by
      rw [List.length_reverse]; exact (d2sq_box_wh (hmem p hp) (hmem q hq)).trans hrat
    have hpre1 : PreB 27 (z.1 ++ PR.reverse) :=
      pre_after_end (g1.pre.mono (by norm_num)) (g1 z.1 (List.infix_refl _)) kR.reverse.pre
        (List.isChain_append.1 hch).1 ez2 (head?_reverse' eR2) aG2 (by omega)
    exact ⟨pre_box_long hpre1 fun p hp q hq => by
        have := hbox p hp q hq; simp only [List.length_append]; omega,
      seg_join3_box (g1.mono (by norm_num)) (kR.reverse.seg.mono (by norm_num)) (g2.mono (by norm_num))
        g1.suf kR.reverse.pre kR.reverse.suf g2.pre hch ez2 (head?_reverse' eR2) aG2
        (getLast?_reverse' eR1) ez3 aG1.symm (by omega) (by omega)
        (fun p hp q hq => (hbox p hp q hq).trans (Nat.mul_le_mul_right _ (by norm_num)))⟩

theorem sRun_dil (hg : GoodS go) (hz : GoodZ goZ) (hgd : GoodSD go) (hzd : GoodZD goZ)
    {U V : ℕ} {pi x : Cell} {s : SStep} {P : List Cell} (hv : sValid U V pi x s)
    (hcand : SCandOK U V s) (h : sRun go goZ U V pi x s = some P) : DS P := by
  cases s with
  | sep c j =>
    have hv' := hv
    simp only [sValid, ShapeOK] at hv
    simp only [SCandOK] at hcand
    have hcov := sRun_sound hg hz hv' h
    obtain ⟨-, hch, hmem⟩ := cover1_facts hcov
    unfold sRun at h
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨P1, h1, Q, h2, rfl⟩ := h
    have k1 := cGo_corner h1
    have l1 := (cGo_dil h1).2.2.1
    have cQ := hg _ _ _ _ h2
    simp only at l1
    obtain ⟨-, e1⟩ := cover1_ends (cGo_sound h1)
    obtain ⟨e2, -⟩ := cover1_ends cQ
    have dQ := hgd _ _ _ _ h2
    have hrat : U ^ 2 + V ^ 2 ≤ 27 * P1.length := by
      rw [l1]; exact box_ratio_sep hcand.1 hv.2.1.2.2.1 hv.2.1.2.2.2 hv.2.2.1.2.2.1 (by omega)
    exact ⟨pre_box_long (k1.pre.mono (by norm_num)) fun p hp q hq =>
        (d2sq_box_wh (hmem p hp) (hmem q hq)).trans hrat,
      seg_join (k1.seg.mono (by norm_num)) dQ.2 k1.suf dQ.1 hch e1 e2 (adj_left (by omega)) (by omega)⟩
  | zoom c r =>
    simp only [sValid] at hv
    simp only [SCandOK] at hcand
    unfold sRun at h
    rcases orElse_some h with h | h <;>
      exact sZoomBit_dil hz hzd hv.2.2.1 hv.2.2.2.1 hv.2.2.2.2.1 hcand h
  | lsplit c r a b =>
    have hv' := hv
    simp only [sValid, ShapeOK] at hv
    simp only [SCandOK] at hcand
    have hcov := sRun_sound hg hz hv' h
    obtain ⟨-, hch, hmem⟩ := cover1_facts hcov
    unfold sRun at h
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨P1, h1, P2, h2, P3, h3, rfl⟩ := h
    have k1 := cGo_corner h1
    have k2 := cGo_corner h2
    have l2 := (cGo_dil h2).2.2.1
    simp only at l2
    obtain ⟨-, e1⟩ := cover1_ends (cGo_sound h1)
    obtain ⟨f1, f2⟩ := cover1_ends (cGo_sound h2)
    obtain ⟨g1, -⟩ := cover1_ends (hg _ _ _ _ h3)
    have d3 := hgd _ _ _ _ h3
    have hrat : U ^ 2 + V ^ 2 ≤ 10 * P2.length := by
      rw [l2]
      exact box_ratio_zoomR hcand.2.1 (by omega) (by omega) hv.2.2.1.2.2.1 hv.2.2.2.2.1.2.2.1
        hv.2.2.2.1.2.2.1 hv.2.2.2.1.2.2.2
    have hbox : ∀ p ∈ P1 ++ P2 ++ P3, ∀ q ∈ P1 ++ P2 ++ P3, d2sq p q ≤ 10 * P2.length :=
      fun p hp q hq => (d2sq_box_wh (hmem p hp) (hmem q hq)).trans hrat
    have hpre12 : PreB 27 (P1 ++ P2) :=
      pre_after_end (k1.pre.mono (by norm_num)) k1.endB4 k2.pre (List.isChain_append.1 hch).1
        e1 f1 (adj_left (by omega)) (by omega)
    exact ⟨pre_box_long hpre12 fun p hp q hq => by
        have := hbox p hp q hq; simp only [List.length_append]; omega,
      seg_join3_box (k1.seg.mono (by norm_num)) (k2.seg.mono (by norm_num)) d3.2
        k1.suf k2.pre k2.suf d3.1 hch e1 f1 (adj_left (by omega)) f2 g1 (adj_left (by omega)).symm
        (by omega) (by omega)
        (fun p hp q hq => (hbox p hp q hq).trans (Nat.mul_le_mul_right _ (by norm_num)))⟩
  | uturn c =>
    simp only [sValid] at hv
    unfold sRun at h
    rcases orElse_some h with h | h <;> exact sUturnBit_dil hv.2.1 hv.2.2.1 hv.2.2.2.1 h

theorem sCan_dil (hg : GoodS go) (hz : GoodZ goZ) (hgd : GoodSD go) (hzd : GoodZD goZ)
    {U V : ℕ} {pi x : Cell} {P : List Cell} (h : sCan go goZ U V pi x = some P) : DS P := by
  unfold sCan at h
  split_ifs at h with hl
  · have hc := leafG_sound h
    obtain ⟨-, hch, hm⟩ := cover1_facts hc
    have g := segB_box_euclid hch hm (sLeaf_sq hl)
    exact ⟨g.pre.mono (by norm_num), g.mono (by norm_num)⟩
  · split at h
    · rename_i s hs
      have hv := List.find?_some hs
      have hmem := mem_sCands_ok (mem_sCandsOrd.1 (List.mem_of_find?_eq_some hs))
      simp only [sValidO, decide_eq_true_eq, Bool.false_eq_true, ↓reduceIte] at hv hmem
      exact sRun_dil hg hz hgd hzd hv hmem h
    · rename_i s hs
      have hv := List.find?_some hs
      have hmem := mem_sCands_ok (mem_sCandsOrd.1 (List.mem_of_find?_eq_some hs))
      simp only [sValidO, decide_eq_true_eq, ↓reduceIte] at hv hmem
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨Q, hQ, rfl⟩ := h
      have d := sRun_dil hg hz hgd hzd hv hmem hQ
      have hsw : ∀ p ∈ Q, ∀ q ∈ Q, d2sq p.swap q.swap = d2sq p q := fun p _ q _ => d2sq_swap p q
      exact ⟨d.1.map hsw, d.2.map hsw⟩
    · cases h

theorem sStep_dil (hg : GoodS go) (hz : GoodZ goZ) (hgd : GoodSD go) (hzd : GoodZD goZ)
    {B : Box} {pi x : Cell} {P : List Cell} (h : sStep go goZ B pi x = some P) : DS P := by
  unfold sStep at h
  by_cases hx : B.mem x
  · simp only [hx, not_true_eq_false, ↓reduceIte] at h
    by_cases hinv : Inv1 B pi x
    · simp only [hinv, ↓reduceIte, Option.some.injEq] at h
      subst h
      have d := stPath_dil hinv
      exact ⟨d.preB.mono (by norm_num), d.segB.mono (by norm_num)⟩
    · simp only [hinv, ↓reduceIte] at h
      split at h
      · cases h
      · rename_i k hk
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨Q, hQ, rfl⟩ := h
        obtain ⟨-, -, hm⟩ := cover1_facts (sCan_sound hg hz hQ)
        have d := sCan_dil hg hz hgd hzd hQ
        have hf : ∀ p ∈ Q, ∀ q ∈ Q, d2sq (fto B k false p) (fto B k false q) = d2sq p q :=
          fun p hp q hq => d2sq_fto (by simpa [fU, fV] using hm p hp) (by simpa [fU, fV] using hm q hq)
        exact ⟨d.1.map hf, d.2.map hf⟩
  · simp only [hx, not_false_eq_true, ↓reduceIte] at h
    cases h

end

/-! ## Z steps -/

section
variable {go : Box → Cell → Cell → Option (List Cell)}
  {goZ : Box → Cell → Cell → Cell → Cell → Option ZRes}

theorem zRun_dil (hz : GoodZ goZ) (hgd : GoodSD go) (hzd : GoodZD goZ)
    {U V : ℕ} {pi x E1 E2 : Cell} {s : ZStep} {z : ZRes}
    (hsh : ShapeOK (boxO U V)) (hVU : V ≤ U)
    (hv : zValid U V x s) (hcand : ZCandOK U V s)
    (h : zRun go goZ U V pi x E1 E2 s = some z) : DZ1 z.1 ∧ DZ2 z.2.1 := by
  cases s with
  | hsplit r =>
    unfold zRun at h
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨A, hA, P, hP, rfl⟩ := h
    exact ⟨(cGo_corner hA).z1, hgd _ _ _ _ hP⟩
  | vsplit c =>
    unfold zRun at h
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨A, hA, P, hP, rfl⟩ := h
    exact ⟨(cGo_corner hA).z1, hgd _ _ _ _ hP⟩
  | zoom c r =>
    simp only [zValid] at hv
    have sq := hv.2.2.2.1
    have sR := hv.2.2.2.2.1
    have sT := hv.2.2.2.2.2.1
    have sq' := sq; have sR' := sR; have sT' := sT
    unfold ShapeOK at sq' sR' sT'
    simp only at sq' sR' sT'
    have hnw := hv.1; unfold zWide at hnw
    simp only [ZCandOK] at hcand
    unfold zRun at h
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨PR, hPR, PT, hPT, z', hz', rfl⟩ := h
    have kR := cGo_corner hPR
    have kT := cGo_corner hPT
    obtain ⟨eR1, eR2⟩ := cover1_ends (cGo_sound hPR)
    obtain ⟨eT1, eT2⟩ := cover1_ends (cGo_sound hPT)
    have lR := (cGo_dil hPR).2.2.1
    have lT := (cGo_dil hPT).2.2.1
    obtain ⟨-, -, mPR⟩ := cover1_facts (cGo_sound hPR)
    obtain ⟨-, -, mPT⟩ := cover1_facts (cGo_sound hPT)
    have cz := hz _ _ _ _ _ _ hz'
    obtain ⟨-, ez2, ez3, -⟩ := zcover_ends cz
    obtain ⟨-, -, cz1, cz2, mz1, mz2⟩ := zcover_facts cz
    obtain ⟨d1, d2⟩ := hzd _ _ _ _ _ _ sq hz'
    simp only at lR lT
    have hratR : U ^ 2 + V ^ 2 ≤ 10 * PR.length := by
      rw [lR]; exact box_ratio_zoomR hcand.2.1 (by omega) (by omega) sq'.2.2.1 sT'.2.2.1 sR'.2.2.1 sR'.2.2.2
    have hratT : c ^ 2 + V ^ 2 ≤ 10 * PT.length := by
      rw [lT]; exact box_ratio_zcol hVU (by omega) hcand.1 hcand.2.1 hcand.2.2.2 (by omega)
    have mUV_z1 : ∀ p ∈ z'.1, (boxO U V).mem p := fun p hp => by
      have := mz1 p hp; simp only [Box.mem, boxO] at this ⊢; omega
    have mUV_z2 : ∀ p ∈ z'.2.1, (boxO U V).mem p := fun p hp => by
      have := mz2 p hp; simp only [Box.mem, boxO] at this ⊢; omega
    have mUV_PR : ∀ p ∈ PR, (boxO U V).mem p := fun p hp => by
      have := mPR p hp; simp only [Box.mem, boxO] at this ⊢; omega
    have mCol_z1 : ∀ p ∈ z'.1, (boxO c V).mem p := fun p hp => by
      have := mz1 p hp; simp only [Box.mem, boxO] at this ⊢; omega
    have mCol_z2 : ∀ p ∈ z'.2.1, (boxO c V).mem p := fun p hp => by
      have := mz2 p hp; simp only [Box.mem, boxO] at this ⊢; omega
    have mCol_PT : ∀ p ∈ PT, (boxO c V).mem p := fun p hp => by
      have := mPT p hp; simp only [Box.mem, boxO] at this ⊢; omega
    have a1 : Adj (pickC (c - 1, 0) (c - 1, 1) (col E1)) (c, (pickC (c - 1, 0) (c - 1, 1) (col E1)).2) :=
      adj_pickC_right' (by omega)
    have a2 : Adj (pickC (0, r - 1) (1, r - 1) (col E2)) ((pickC (0, r - 1) (1, r - 1) (col E2)).1, r) :=
      adj_pickC_up' (by omega)
    cases hzt : z'.2.2
    · simp only [hzt, Bool.false_eq_true, ↓reduceIte] at ez2 ez3 ⊢
      refine ⟨z1_xc_box d1 kR (isChain_append_of cz1 kR.ch ez2 eR1 a1) ez2 eR1 a1 ?_,
        z2_cx_box kT d2 (isChain_append_of kT.ch cz2 eT2 ez3 a2.symm) eT2 ez3 a2.symm ?_⟩
      · intro p hp q hq
        have hp' : (boxO U V).mem p := by rcases List.mem_append.1 hp with h | h; exact mUV_z1 p h; exact mUV_PR p h
        have hq' : (boxO U V).mem q := by rcases List.mem_append.1 hq with h | h; exact mUV_z1 q h; exact mUV_PR q h
        exact (d2sq_box_wh hp' hq').trans hratR
      · intro p hp q hq
        have hp' : (boxO c V).mem p := by rcases List.mem_append.1 hp with h | h; exact mCol_PT p h; exact mCol_z2 p h
        have hq' : (boxO c V).mem q := by rcases List.mem_append.1 hq with h | h; exact mCol_PT q h; exact mCol_z2 q h
        exact ((d2sq_box_wh hp' hq').trans hratT).trans (Nat.mul_le_mul_right _ (by norm_num))
    · simp only [hzt, ↓reduceIte] at ez2 ez3 ⊢
      refine ⟨z1_xc_box d1 kT.reverse
          (isChain_append_of cz1 kT.reverse.ch ez2 (head?_reverse' eT2) a2)
          ez2 (head?_reverse' eT2) a2 ?_,
        z2_cx_box kR.reverse d2
          (isChain_append_of kR.reverse.ch cz2 (getLast?_reverse' eR1) ez3 a1.symm)
          (getLast?_reverse' eR1) ez3 a1.symm ?_⟩
      · intro p hp q hq
        have hp' : (boxO c V).mem p := by
          rcases List.mem_append.1 hp with h | h; exact mCol_z1 p h; exact mCol_PT p (List.mem_reverse.1 h)
        have hq' : (boxO c V).mem q := by
          rcases List.mem_append.1 hq with h | h; exact mCol_z1 q h; exact mCol_PT q (List.mem_reverse.1 h)
        rw [List.length_reverse]
        exact (d2sq_box_wh hp' hq').trans hratT
      · intro p hp q hq
        have hp' : (boxO U V).mem p := by
          rcases List.mem_append.1 hp with h | h; exact mUV_PR p (List.mem_reverse.1 h); exact mUV_z2 p h
        have hq' : (boxO U V).mem q := by
          rcases List.mem_append.1 hq with h | h; exact mUV_PR q (List.mem_reverse.1 h); exact mUV_z2 q h
        rw [List.length_reverse]
        exact ((d2sq_box_wh hp' hq').trans hratR).trans (Nat.mul_le_mul_right _ (by norm_num))
  | vpeel c =>
    simp only [zValid] at hv
    have sL := hv.2.1
    have sR := hv.2.2.1
    have sL' := sL; have sR' := sR; have hsh' := hsh
    unfold ShapeOK at sL' sR' hsh'
    simp only [boxO] at sL' sR' hsh'
    simp only [ZCandOK] at hcand
    unfold zRun at h
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨PR, hPR, z', hz', rfl⟩ := h
    have kR := cGo_corner hPR
    obtain ⟨eR1, eR2⟩ := cover1_ends (cGo_sound hPR)
    have lR := (cGo_dil hPR).2.2.1
    obtain ⟨-, -, mPR⟩ := cover1_facts (cGo_sound hPR)
    have cz := hz _ _ _ _ _ _ hz'
    obtain ⟨-, ez2, ez3, -⟩ := zcover_ends cz
    obtain ⟨-, -, cz1, cz2, mz1, mz2⟩ := zcover_facts cz
    obtain ⟨d1, d2⟩ := hzd _ _ _ _ _ _ sL hz'
    simp only at lR
    have hratR : U ^ 2 + V ^ 2 ≤ 10 * PR.length := by
      rw [lR]; exact box_ratio_peel hsh'.2.2.1 hsh'.2.2.2 hcand.2 (by omega)
    have mUV_z1 : ∀ p ∈ z'.1, (boxO U V).mem p := fun p hp => by
      have := mz1 p hp; simp only [Box.mem, boxO] at this ⊢; omega
    have mUV_z2 : ∀ p ∈ z'.2.1, (boxO U V).mem p := fun p hp => by
      have := mz2 p hp; simp only [Box.mem, boxO] at this ⊢; omega
    have mUV_PR : ∀ p ∈ PR, (boxO U V).mem p := fun p hp => by
      have := mPR p hp; simp only [Box.mem, boxO] at this ⊢; omega
    have a1 : Adj (pickC (c - 1, 0) (c - 1, 1) (col E1)) (c, (pickC (c - 1, 0) (c - 1, 1) (col E1)).2) :=
      adj_pickC_right' (by omega)
    cases hzt : z'.2.2
    · simp only [hzt, Bool.false_eq_true, ↓reduceIte] at ez2 ez3 ⊢
      refine ⟨z1_xc_box d1 kR (isChain_append_of cz1 kR.ch ez2 eR1 a1) ez2 eR1 a1 ?_, d2⟩
      intro p hp q hq
      have hp' : (boxO U V).mem p := by rcases List.mem_append.1 hp with h | h; exact mUV_z1 p h; exact mUV_PR p h
      have hq' : (boxO U V).mem q := by rcases List.mem_append.1 hq with h | h; exact mUV_z1 q h; exact mUV_PR q h
      exact (d2sq_box_wh hp' hq').trans hratR
    · simp only [hzt, ↓reduceIte] at ez2 ez3 ⊢
      refine ⟨d1, z2_cx_box kR.reverse d2
        (isChain_append_of kR.reverse.ch cz2 (getLast?_reverse' eR1) ez3 a1.symm)
        (getLast?_reverse' eR1) ez3 a1.symm ?_⟩
      intro p hp q hq
      have hp' : (boxO U V).mem p := by
        rcases List.mem_append.1 hp with h | h; exact mUV_PR p (List.mem_reverse.1 h); exact mUV_z2 p h
      have hq' : (boxO U V).mem q := by
        rcases List.mem_append.1 hq with h | h; exact mUV_PR q (List.mem_reverse.1 h); exact mUV_z2 q h
      rw [List.length_reverse]
      exact ((d2sq_box_wh hp' hq').trans hratR).trans (Nat.mul_le_mul_right _ (by norm_num))
  | hpeel r =>
    simp only [zValid] at hv
    have sB := hv.2.2.1
    have sT := hv.2.2.2.1
    have sB' := sB; have sT' := sT; have hsh' := hsh
    unfold ShapeOK at sB' sT' hsh'
    simp only [boxO] at sB' sT' hsh'
    simp only [ZCandOK] at hcand
    unfold zRun at h
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨PT, hPT, z', hz', rfl⟩ := h
    have kT := cGo_corner hPT
    obtain ⟨eT1, eT2⟩ := cover1_ends (cGo_sound hPT)
    have lT := (cGo_dil hPT).2.2.1
    obtain ⟨-, -, mPT⟩ := cover1_facts (cGo_sound hPT)
    have cz := hz _ _ _ _ _ _ hz'
    obtain ⟨-, ez2, ez3, -⟩ := zcover_ends cz
    obtain ⟨-, -, cz1, cz2, mz1, mz2⟩ := zcover_facts cz
    obtain ⟨d1, d2⟩ := hzd _ _ _ _ _ _ sB hz'
    simp only at lT
    have hratT : U ^ 2 + V ^ 2 ≤ 10 * PT.length := by
      rw [lT]
      have := box_ratio_peel hsh'.2.2.2 hsh'.2.2.1 hcand.2 (by omega)
      rw [Nat.add_comm, Nat.mul_comm (V - r)] at this
      exact this
    have mUV_z1 : ∀ p ∈ z'.1, (boxO U V).mem p := fun p hp => by
      have := mz1 p hp; simp only [Box.mem, boxO] at this ⊢; omega
    have mUV_z2 : ∀ p ∈ z'.2.1, (boxO U V).mem p := fun p hp => by
      have := mz2 p hp; simp only [Box.mem, boxO] at this ⊢; omega
    have mUV_PT : ∀ p ∈ PT, (boxO U V).mem p := fun p hp => by
      have := mPT p hp; simp only [Box.mem, boxO] at this ⊢; omega
    have a2 : Adj (pickC (0, r - 1) (1, r - 1) (col E2)) ((pickC (0, r - 1) (1, r - 1) (col E2)).1, r) :=
      adj_pickC_up' (by omega)
    cases hzt : z'.2.2
    · simp only [hzt, Bool.false_eq_true, ↓reduceIte] at ez2 ez3 ⊢
      refine ⟨d1, z2_cx_box kT d2 (isChain_append_of kT.ch cz2 eT2 ez3 a2.symm) eT2 ez3 a2.symm ?_⟩
      intro p hp q hq
      have hp' : (boxO U V).mem p := by rcases List.mem_append.1 hp with h | h; exact mUV_PT p h; exact mUV_z2 p h
      have hq' : (boxO U V).mem q := by rcases List.mem_append.1 hq with h | h; exact mUV_PT q h; exact mUV_z2 q h
      exact ((d2sq_box_wh hp' hq').trans hratT).trans (Nat.mul_le_mul_right _ (by norm_num))
    · simp only [hzt, ↓reduceIte] at ez2 ez3 ⊢
      refine ⟨z1_xc_box d1 kT.reverse
        (isChain_append_of cz1 kT.reverse.ch ez2 (head?_reverse' eT2) a2)
        ez2 (head?_reverse' eT2) a2 ?_, d2⟩
      intro p hp q hq
      have hp' : (boxO U V).mem p := by
        rcases List.mem_append.1 hp with h | h; exact mUV_z1 p h; exact mUV_PT p (List.mem_reverse.1 h)
      have hq' : (boxO U V).mem q := by
        rcases List.mem_append.1 hq with h | h; exact mUV_z1 q h; exact mUV_PT q (List.mem_reverse.1 h)
      rw [List.length_reverse]
      exact (d2sq_box_wh hp' hq').trans hratT

theorem zCan_dil (hz : GoodZ goZ) (hgd : GoodSD go) (hzd : GoodZD goZ)
    {U V : ℕ} {pi x E1 E2 : Cell} {z : ZRes} (hsh : ShapeOK (boxO U V)) (hVU : V ≤ U)
    (h : zCan go goZ U V pi x E1 E2 = some z) : DZ1 z.1 ∧ DZ2 z.2.1 := by
  unfold zCan at h
  split_ifs at h with hl
  · have cz := zLeafT_sound h
    obtain ⟨-, -, c1, c2, m1, m2⟩ := zcover_facts cz
    have hK := zLeaf_sq hl
    have g1 : SegB 10 z.1 := segB_box_euclid c1 m1 hK
    have g2 : SegB 10 z.2.1 := segB_box_euclid c2 m2 hK
    exact ⟨⟨g1.pre.mono (by norm_num), g1.suf.mono (by norm_num), g1 z.1 (List.infix_refl _),
        g1.mono (by norm_num)⟩,
      ⟨g2.pre.mono (by norm_num), g2.mono (by norm_num)⟩⟩
  · split at h
    · rename_i s hs
      have hv := List.find?_some hs
      have hmem := mem_zCands_ok (mem_zCandsOrd.1 (List.mem_of_find?_eq_some hs))
      simp only [decide_eq_true_eq] at hv
      exact zRun_dil hz hgd hzd hsh hVU hv hmem h
    · cases h

theorem DZ1.map {f : Cell → Cell} {P : List Cell} (h : DZ1 P)
    (hf : ∀ x ∈ P, ∀ y ∈ P, d2sq (f x) (f y) = d2sq x y) : DZ1 (P.map f) :=
  ⟨h.1.map hf, h.2.1.map hf, h.2.2.1.map hf, h.2.2.2.map hf⟩

theorem DZ2.map {f : Cell → Cell} {P : List Cell} (h : DZ2 P)
    (hf : ∀ x ∈ P, ∀ y ∈ P, d2sq (f x) (f y) = d2sq x y) : DZ2 (P.map f) :=
  ⟨h.1.map hf, h.2.map hf⟩

theorem zStep_dil (hg : GoodS go) (hz : GoodZ goZ) (hgd : GoodSD go) (hzd : GoodZD goZ)
    {Q : Box} {pi x e1 e2 : Cell} {z : ZRes} (hsh : ShapeOK Q)
    (h : zStep go goZ Q pi x e1 e2 = some z) : DZ1 z.1 ∧ DZ2 z.2.1 := by
  have hsh' : ShapeOK (boxO (fU Q (decide (Q.w < Q.h))) (fV Q (decide (Q.w < Q.h)))) ∧
      fV Q (decide (Q.w < Q.h)) ≤ fU Q (decide (Q.w < Q.h)) := by
    unfold ShapeOK at hsh ⊢
    unfold fU fV boxO
    by_cases hwh : Q.w < Q.h
    · simp only [hwh, decide_true, ↓reduceIte]; omega
    · simp only [hwh, decide_false, Bool.false_eq_true, ↓reduceIte]; omega
  unfold zStep at h
  by_cases hm : Q.mem x ∧ Q.mem e1 ∧ Q.mem e2
  · simp only [hm, and_self, not_true_eq_false, ↓reduceIte] at h
    split at h
    · cases h
    · rename_i k hk
      split_ifs at h with ha hb
      · simp only [Option.map_eq_some_iff] at h
        obtain ⟨z', hz', rfl⟩ := h
        obtain ⟨r1, r2⟩ := zCan_dil hz hgd hzd hsh'.1 hsh'.2 hz'
        obtain ⟨-, -, -, -, m1, m2⟩ := zcover_facts (zCan_sound hg hz hz')
        exact ⟨r1.map fun p hp q hq => d2sq_fto (m1 p hp) (m1 q hq),
          r2.map fun p hp q hq => d2sq_fto (m2 p hp) (m2 q hq)⟩
      · simp only [Option.map_eq_some_iff] at h
        obtain ⟨z', hz', rfl⟩ := h
        obtain ⟨r1, r2⟩ := zCan_dil hz hgd hzd hsh'.1 hsh'.2 hz'
        obtain ⟨-, -, -, -, m1, m2⟩ := zcover_facts (zCan_sound hg hz hz')
        exact ⟨r1.map fun p hp q hq => d2sq_fto (m1 p hp) (m1 q hq),
          r2.map fun p hp q hq => d2sq_fto (m2 p hp) (m2 q hq)⟩
  · simp only [hm, not_false_eq_true, ↓reduceIte] at h
    cases h

end

theorem gen1_dil : ∀ n, GoodSD (sGo n) ∧ GoodZD (zGo n)
  | 0 => ⟨fun _ _ _ _ h => by simp [sGo] at h, fun _ _ _ _ _ _ _ h => by simp [zGo] at h⟩
  | n + 1 => by
    obtain ⟨hs, hz⟩ := gen1_sound n
    obtain ⟨hsd, hzd⟩ := gen1_dil n
    exact ⟨fun B pi x P h => sStep_dil hs hz hsd hzd (by simpa only [sGo] using h),
      fun Q pi x e1 e2 z hsh h => zStep_dil hs hz hsd hzd hsh (by simpa only [zGo] using h)⟩

/-- **Dilation of the one-interior construction** (Euclidean): every
prefix `S` of a path `onePath` returns has `d2sq(ends) ≤ 27 |S|`, every
segment `d2sq(ends) ≤ 44 |S|`. -/
theorem onePath_dil {B : Box} {pi x : Cell} {P : List Cell} (h : onePath B pi x = some P) : DS P :=
  (gen1_dil _).1 _ _ _ _ h

end StGilbert
