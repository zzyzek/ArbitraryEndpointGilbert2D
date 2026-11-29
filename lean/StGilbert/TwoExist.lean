/-
SPDX-License-Identifier: CC0-1.0
Dedicated to the public domain under CC0 1.0 Universal.
-/
import StGilbert.Two

/-!
# Both ends interior: a valid W step on large boxes

For an `InvW` job on a box with both sides at least 10 some candidate step
is valid (`wWitness`). A good cut (`GoodCut`) is in the middle third and
gives two parts with aspect at most 3 and even area. If a good cut separates
the ends, the sep there is valid. Otherwise one of four peels is valid: the
smallest good cut in x with the ends right of it, the largest with the ends
left of it, and the same in y. A peel fails only if an end is next to its
cut and in an edge row (x) or an edge column (y) (`blkXR` … `blkYB`); an end
cannot block an x-peel and a y-peel, and the extreme good cuts then separate
the ends. Reference: `provable/witness_w.js`.
-/

namespace StGilbert.Two

theorem mem_cutsM {L c : ℕ} (h1 : 4 ≤ c) (h2 : c + 4 ≤ L) (h3 : L ≤ 3 * c) (h4 : 3 * c ≤ 2 * L) :
    c ∈ cutsM L := by
  unfold cutsM
  simp only [List.mem_filter, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
    or_false, decide_eq_true_eq]
  refine ⟨?_, h1, h2, h3, h4⟩
  by_cases hc : c ≤ L / 2
  · exact ⟨L / 2 - c, by omega, Or.inl (by omega)⟩
  · exact ⟨c - L / 2 - 1, by omega, Or.inr (by omega)⟩

/-! ## Good cuts -/

/-- A cut of side `L` (other side `M`) in the middle third with parts of
aspect at most 3 and even area. -/
def GoodCut (L M c : ℕ) : Prop :=
  4 ≤ c ∧ c + 4 ≤ L ∧ L ≤ 3 * c ∧ 3 * c ≤ 2 * L ∧ M ≤ 3 * c ∧ M ≤ 3 * (L - c) ∧
    (M % 2 = 0 ∨ c % 2 = 0)

/-- The smallest good cut (if any). -/
def cLo (L M : ℕ) : ℕ :=
  if M % 2 = 1 ∧ (max (max ((L + 2) / 3) ((M + 2) / 3)) 4) % 2 = 1 then
    max (max ((L + 2) / 3) ((M + 2) / 3)) 4 + 1
  else max (max ((L + 2) / 3) ((M + 2) / 3)) 4

/-- The largest good cut (if any). -/
def cHi (L M : ℕ) : ℕ :=
  if M % 2 = 1 ∧ (min (min (2 * L / 3) (L - (M + 2) / 3)) (L - 4)) % 2 = 1 then
    min (min (2 * L / 3) (L - (M + 2) / 3)) (L - 4) - 1
  else min (min (2 * L / 3) (L - (M + 2) / 3)) (L - 4)

theorem cLo_good {L M : ℕ} (hL : 10 ≤ L) (h : cLo L M ≤ cHi L M) : GoodCut L M (cLo L M) := by
  unfold cLo cHi at *
  unfold GoodCut
  split_ifs at * <;> omega

theorem cHi_good {L M : ℕ} (hL : 10 ≤ L) (h : cLo L M ≤ cHi L M) : GoodCut L M (cHi L M) := by
  unfold cLo cHi at *
  unfold GoodCut
  split_ifs at * <;> omega

/-- The good cut after the smallest one (step 2 when parity is needed). -/
def cNx (L M : ℕ) : ℕ := if M % 2 = 1 then cLo L M + 2 else cLo L M + 1

theorem cNx_good {L M : ℕ} (hL : 10 ≤ L) (h : cNx L M ≤ cHi L M) : GoodCut L M (cNx L M) := by
  unfold cNx cLo cHi at *
  unfold GoodCut
  split_ifs at * <;> omega

theorem cLo_lt_cNx (L M : ℕ) : cLo L M < cNx L M := by
  unfold cNx; split_ifs <;> omega

set_option maxHeartbeats 2000000 in
/-- In a box with both sides at least 10 and aspect at most 3, if one side
has no good cut, the other has at least three, the middle one `cNx`. -/
theorem good_spread {U V : ℕ} (hU : 10 ≤ U) (hV : 10 ≤ V) (h1 : U ≤ 3 * V) (h2 : V ≤ 3 * U)
    (h : ¬ cLo U V ≤ cHi U V) : cNx V U + 1 ≤ cHi V U := by
  unfold cNx cLo cHi at *
  rcases Nat.mod_two_eq_zero_or_one U with hu | hu <;> rcases Nat.mod_two_eq_zero_or_one V with hv | hv <;>
    simp only [hu, hv, zero_ne_one, false_and, ↓reduceIte, true_and] at h ⊢ <;>
    (try split_ifs at h ⊢) <;> omega

/-! ## Valid steps from good cuts -/

theorem evenB_part {U V c : ℕ} (hUV : U * V % 2 = 0) (hp : V % 2 = 0 ∨ c % 2 = 0) :
    c * V % 2 = 0 ∧ (U - c) * V % 2 = 0 := by
  rw [Nat.mul_mod] at hUV
  constructor <;> rw [Nat.mul_mod] <;>
    rcases Nat.mod_two_eq_zero_or_one U with h1 | h1 <;> rcases Nat.mod_two_eq_zero_or_one V with h2 | h2 <;>
    simp only [h1, h2] at hUV hp ⊢ <;> omega

theorem sepx_valid {lp : Bool} {U V c sx sy tx ty : ℕ} (hg : GoodCut U V c) (hUV : U * V % 2 = 0)
    (hU3 : U ≤ 3 * V) (hV : 4 ≤ V) (hsep : (sx < c ∧ c ≤ tx) ∨ (tx < c ∧ c ≤ sx)) :
    wValid lp U V (sx, sy) (tx, ty) (.sepx c) := by
  unfold GoodCut at hg
  obtain ⟨e1, e2⟩ := evenB_part hUV hg.2.2.2.2.2.2
  simp only [wValid, ShapeOK, evenB]
  refine ⟨⟨fun h => by omega, fun h => by omega⟩, ⟨by omega, by omega, by omega, by omega⟩,
    ⟨by omega, by omega, by omega, by omega⟩, Or.inl e1, Or.inl e2⟩

theorem sepy_valid {lp : Bool} {U V r sx sy tx ty : ℕ} (hg : GoodCut V U r) (hUV : U * V % 2 = 0)
    (hV3 : V ≤ 3 * U) (hU : 4 ≤ U) (hsep : (sy < r ∧ r ≤ ty) ∨ (ty < r ∧ r ≤ sy)) :
    wValid lp U V (sx, sy) (tx, ty) (.sepy r) := by
  unfold GoodCut at hg
  have hVU : V * U % 2 = 0 := by rw [Nat.mul_comm]; exact hUV
  obtain ⟨e1, e2⟩ := evenB_part hVU hg.2.2.2.2.2.2
  simp only [wValid, ShapeOK, evenB]
  refine ⟨⟨fun h => by omega, fun h => by omega⟩, ⟨by omega, by omega, by omega, by omega⟩,
    ⟨by omega, by omega, by omega, by omega⟩, Or.inl (by rw [Nat.mul_comm]; exact e1),
    Or.inl (by rw [Nat.mul_comm]; exact e2)⟩

/-- An x-peel at `c` with the ends right of it fails only for these
positions. -/
def blkXR (V c : ℕ) (s t : Cell) : Prop :=
  s = (c, V - 1) ∨ s = (c, V - 2) ∨ t = (c, V - 1) ∨ t = (c, V - 2) ∨ trapAt (c, 0) s t

def blkXL (V c : ℕ) (s t : Cell) : Prop :=
  s = (c - 1, 0) ∨ s = (c - 1, 1) ∨ t = (c - 1, 0) ∨ t = (c - 1, 1) ∨ trapAt (c - 1, V - 1) s t

def blkYT (U r : ℕ) (s t : Cell) : Prop :=
  s = (U - 1, r) ∨ s = (U - 2, r) ∨ t = (U - 1, r) ∨ t = (U - 2, r) ∨ trapAt (0, r) s t

def blkYB (U r : ℕ) (s t : Cell) : Prop :=
  s = (0, r - 1) ∨ s = (1, r - 1) ∨ t = (0, r - 1) ∨ t = (1, r - 1) ∨ trapAt (U - 1, r - 1) s t

theorem peelxR_valid {lp : Bool} {U V c : ℕ} {s t : Cell} (hg : GoodCut U V c) (hUV : U * V % 2 = 0)
    (hU3 : U ≤ 3 * V) (hV : 10 ≤ V) (hs : c ≤ s.1) (ht : c ≤ t.1) (hb : ¬ blkXR V c s t) :
    wValid lp U V s t (.peelx c) := by
  unfold GoodCut at hg
  obtain ⟨e1, e2⟩ := evenB_part hUV hg.2.2.2.2.2.2
  unfold blkXR at hb
  simp only [wValid, ShapeOK, evenB]
  refine ⟨⟨fun _ => ht, fun _ => hs⟩, ⟨by omega, by omega, by omega, by omega⟩,
    ⟨by omega, by omega, by omega, by omega⟩, e1, e2, ?_⟩
  simp only [hs, ↓reduceIte]
  exact ⟨fun h => hb (Or.inl h),
    fun h => hb (Or.inr (Or.inl h)), fun h => hb (Or.inr (Or.inr (Or.inl h))),
    fun h => hb (Or.inr (Or.inr (Or.inr (Or.inl h)))), fun h => hb (Or.inr (Or.inr (Or.inr (Or.inr h))))⟩

theorem peelxL_valid {lp : Bool} {U V c : ℕ} {s t : Cell} (hg : GoodCut U V c) (hUV : U * V % 2 = 0)
    (hU3 : U ≤ 3 * V) (hV : 10 ≤ V) (hs : s.1 < c) (ht : t.1 < c) (hb : ¬ blkXL V c s t) :
    wValid lp U V s t (.peelx c) := by
  unfold GoodCut at hg
  obtain ⟨e1, e2⟩ := evenB_part hUV hg.2.2.2.2.2.2
  unfold blkXL at hb
  have hs' : ¬ c ≤ s.1 := by omega
  simp only [wValid, ShapeOK, evenB]
  refine ⟨⟨fun h => by omega, fun h => by omega⟩, ⟨by omega, by omega, by omega, by omega⟩,
    ⟨by omega, by omega, by omega, by omega⟩, e1, e2, ?_⟩
  simp only [hs', ↓reduceIte]
  refine ⟨fun h => hb (Or.inl h),
    fun h => hb (Or.inr (Or.inl h)), fun h => hb (Or.inr (Or.inr (Or.inl h))),
    fun h => hb (Or.inr (Or.inr (Or.inr (Or.inl h)))), fun h => hb (Or.inr (Or.inr (Or.inr (Or.inr h)))), ?_⟩
  unfold wInf; omega

theorem peelyT_valid {lp : Bool} {U V r : ℕ} {s t : Cell} (hg : GoodCut V U r) (hUV : U * V % 2 = 0)
    (hV3 : V ≤ 3 * U) (hU : 10 ≤ U) (hs : r ≤ s.2) (ht : r ≤ t.2) (hb : ¬ blkYT U r s t) :
    wValid lp U V s t (.peely r) := by
  unfold GoodCut at hg
  have hVU : V * U % 2 = 0 := by rw [Nat.mul_comm]; exact hUV
  obtain ⟨e1, e2⟩ := evenB_part hVU hg.2.2.2.2.2.2
  unfold blkYT at hb
  simp only [wValid, ShapeOK, evenB]
  refine ⟨⟨fun _ => ht, fun _ => hs⟩, ⟨by omega, by omega, by omega, by omega⟩,
    ⟨by omega, by omega, by omega, by omega⟩, by rw [Nat.mul_comm]; exact e1,
    by rw [Nat.mul_comm]; exact e2, ?_⟩
  simp only [hs, ↓reduceIte]
  refine ⟨fun h => hb (Or.inl h),
    fun h => hb (Or.inr (Or.inl h)), fun h => hb (Or.inr (Or.inr (Or.inl h))),
    fun h => hb (Or.inr (Or.inr (Or.inr (Or.inl h)))), fun h => hb (Or.inr (Or.inr (Or.inr (Or.inr h)))), ?_⟩
  intro _; unfold wInf; omega

theorem peelyB_valid {lp : Bool} {U V r : ℕ} {s t : Cell} (hg : GoodCut V U r) (hUV : U * V % 2 = 0)
    (hV3 : V ≤ 3 * U) (hU : 10 ≤ U) (hs : s.2 < r) (ht : t.2 < r) (hb : ¬ blkYB U r s t) :
    wValid lp U V s t (.peely r) := by
  unfold GoodCut at hg
  have hVU : V * U % 2 = 0 := by rw [Nat.mul_comm]; exact hUV
  obtain ⟨e1, e2⟩ := evenB_part hVU hg.2.2.2.2.2.2
  unfold blkYB at hb
  have hs' : ¬ r ≤ s.2 := by omega
  simp only [wValid, ShapeOK, evenB]
  refine ⟨⟨fun h => by omega, fun h => by omega⟩, ⟨by omega, by omega, by omega, by omega⟩,
    ⟨by omega, by omega, by omega, by omega⟩, by rw [Nat.mul_comm]; exact e1,
    by rw [Nat.mul_comm]; exact e2, ?_⟩
  simp only [hs', ↓reduceIte]
  refine ⟨fun h => hb (Or.inl h),
    fun h => hb (Or.inr (Or.inl h)), fun h => hb (Or.inr (Or.inr (Or.inl h))),
    fun h => hb (Or.inr (Or.inr (Or.inr (Or.inl h)))), fun h => hb (Or.inr (Or.inr (Or.inr (Or.inr h)))), ?_⟩
  unfold wInf; omega

set_option maxHeartbeats 2000000 in
/-- In a box with both sides at least 10 and aspect at most 3, the two sides
do not both have a single good cut. -/
theorem good_two {U V : ℕ} (hU : 10 ≤ U) (hV : 10 ≤ V) (h1 : U ≤ 3 * V) (h2 : V ≤ 3 * U)
    (hA : cLo U V ≤ cHi U V) (hB : cLo V U ≤ cHi V U) :
    (cLo U V = cHi U V → cLo V U < cHi V U) ∧ (cLo V U = cHi V U → cLo U V < cHi U V) := by
  unfold cLo cHi at *
  rcases Nat.mod_two_eq_zero_or_one U with hu | hu <;> rcases Nat.mod_two_eq_zero_or_one V with hv | hv <;>
    simp only [hu, hv, zero_ne_one, false_and, ↓reduceIte, true_and] at hA hB ⊢ <;>
    (try split_ifs at hA hB ⊢) <;> omega

/-! ## Where a blocked peel's ends are -/

theorem blkXR_pos {V c sx sy tx ty : ℕ} (hs : c ≤ sx) (ht : c ≤ tx) (hne : ¬ (sx = tx ∧ sy = ty))
    (hb : blkXR V c (sx, sy) (tx, ty)) :
    (sx = c ∧ (sy = 1 ∨ sy = V - 1 ∨ sy = V - 2)) ∨ (tx = c ∧ (ty = 1 ∨ ty = V - 1 ∨ ty = V - 2)) := by
  unfold blkXR trapAt Adj at hb
  simp only [Prod.mk.injEq] at hb
  omega

theorem blkXL_pos {V c sx sy tx ty : ℕ} (hs : sx < c) (ht : tx < c) (hne : ¬ (sx = tx ∧ sy = ty))
    (hsV : sy < V) (htV : ty < V)
    (hb : blkXL V c (sx, sy) (tx, ty)) :
    (sx = c - 1 ∧ (sy = 0 ∨ sy = 1 ∨ sy = V - 2)) ∨ (tx = c - 1 ∧ (ty = 0 ∨ ty = 1 ∨ ty = V - 2)) := by
  unfold blkXL trapAt Adj at hb
  simp only [Prod.mk.injEq] at hb
  omega

theorem blkYT_pos {U r sx sy tx ty : ℕ} (hs : r ≤ sy) (ht : r ≤ ty) (hne : ¬ (sx = tx ∧ sy = ty))
    (hb : blkYT U r (sx, sy) (tx, ty)) :
    (sy = r ∧ (sx = 1 ∨ sx = U - 1 ∨ sx = U - 2)) ∨ (ty = r ∧ (tx = 1 ∨ tx = U - 1 ∨ tx = U - 2)) := by
  unfold blkYT trapAt Adj at hb
  simp only [Prod.mk.injEq] at hb
  omega

theorem blkYB_pos {U r sx sy tx ty : ℕ} (hs : sy < r) (ht : ty < r) (hne : ¬ (sx = tx ∧ sy = ty))
    (hsU : sx < U) (htU : tx < U)
    (hb : blkYB U r (sx, sy) (tx, ty)) :
    (sy = r - 1 ∧ (sx = 0 ∨ sx = 1 ∨ sx = U - 2)) ∨ (ty = r - 1 ∧ (tx = 0 ∨ tx = 1 ∨ tx = U - 2)) := by
  unfold blkYB trapAt Adj at hb
  simp only [Prod.mk.injEq] at hb
  omega

/-! ## The witness -/

theorem good_mem {L M c : ℕ} (h : GoodCut L M c) : c ∈ cutsM L := by
  unfold GoodCut at h
  exact mem_cutsM h.1 h.2.1 h.2.2.1 h.2.2.2.1

theorem sepx_mem {U V c : ℕ} (h : GoodCut U V c) : WStep.sepx c ∈ wCands U V := by
  unfold wCands; simp only [List.mem_append, List.mem_map]; left; left; left; exact ⟨c, good_mem h, rfl⟩

theorem sepy_mem {U V r : ℕ} (h : GoodCut V U r) : WStep.sepy r ∈ wCands U V := by
  unfold wCands; simp only [List.mem_append, List.mem_map]; left; left; right; exact ⟨r, good_mem h, rfl⟩

theorem peelx_mem {U V c : ℕ} (h : GoodCut U V c) : WStep.peelx c ∈ wCands U V := by
  unfold wCands; simp only [List.mem_append, List.mem_map]; left; right; exact ⟨c, good_mem h, rfl⟩

theorem peely_mem {U V r : ℕ} (h : GoodCut V U r) : WStep.peely r ∈ wCands U V := by
  unfold wCands; simp only [List.mem_append, List.mem_map]; right; exact ⟨r, good_mem h, rfl⟩

theorem good_bounds {L M c : ℕ} (h : GoodCut L M c) : 4 ≤ c ∧ c + 4 ≤ L := ⟨h.1, h.2.1⟩

set_option maxHeartbeats 1000000 in
/-- Some candidate step of an `InvW` job on a box with both sides at least
10 is valid. -/
theorem wWitness {lp : Bool} {U V : ℕ} {s t : Cell} (hU : 10 ≤ U) (hV : 10 ≤ V)
    (hi : InvW lp U V s t) : ∃ w ∈ wCands U V, wValid lp U V s t w := by
  obtain ⟨sx, sy⟩ := s
  obtain ⟨tx, ty⟩ := t
  have hsh := hi.1
  have hev := hi.2.1
  have hs := hi.2.2.1
  have ht := hi.2.2.2.1
  have hne : ¬ (sx = tx ∧ sy = ty) := fun e => hi.2.2.2.2.1 (by rw [e.1, e.2])
  simp only [ShapeOK, evenB, boxO, Box.mem] at hsh hev hs ht
  by_cases hX : ∃ c, GoodCut U V c ∧ ((sx < c ∧ c ≤ tx) ∨ (tx < c ∧ c ≤ sx))
  · obtain ⟨c, hg, hc⟩ := hX
    exact ⟨_, sepx_mem hg, sepx_valid hg hev hsh.2.2.1 (by omega) hc⟩
  by_cases hY : ∃ r, GoodCut V U r ∧ ((sy < r ∧ r ≤ ty) ∨ (ty < r ∧ r ≤ sy))
  · obtain ⟨r, hg, hr⟩ := hY
    exact ⟨_, sepy_mem hg, sepy_valid hg hev hsh.2.2.2 (by omega) hr⟩
  have nX : ∀ c, GoodCut U V c → ¬ ((sx < c ∧ c ≤ tx) ∨ (tx < c ∧ c ≤ sx)) :=
    fun c hg h => hX ⟨c, hg, h⟩
  have nY : ∀ r, GoodCut V U r → ¬ ((sy < r ∧ r ≤ ty) ∨ (ty < r ∧ r ≤ sy)) :=
    fun r hg h => hY ⟨r, hg, h⟩
  clear hX hY
  -- the peels at the extreme good cuts, where valid
  have tX1 : cLo U V ≤ cHi U V → cLo U V ≤ sx → cLo U V ≤ tx →
      (∃ w ∈ wCands U V, wValid lp U V (sx, sy) (tx, ty) w) ∨
      ((sx = cLo U V ∧ (sy = 1 ∨ sy = V - 1 ∨ sy = V - 2)) ∨
        (tx = cLo U V ∧ (ty = 1 ∨ ty = V - 1 ∨ ty = V - 2))) := by
    intro hA h1 h2
    by_cases hb : blkXR V (cLo U V) (sx, sy) (tx, ty)
    · exact Or.inr (blkXR_pos h1 h2 hne hb)
    · exact Or.inl ⟨_, peelx_mem (cLo_good hU hA),
        peelxR_valid (cLo_good hU hA) hev hsh.2.2.1 hV h1 h2 hb⟩
  have tX2 : cLo U V ≤ cHi U V → sx < cHi U V → tx < cHi U V →
      (∃ w ∈ wCands U V, wValid lp U V (sx, sy) (tx, ty) w) ∨
      ((sx = cHi U V - 1 ∧ (sy = 0 ∨ sy = 1 ∨ sy = V - 2)) ∨
        (tx = cHi U V - 1 ∧ (ty = 0 ∨ ty = 1 ∨ ty = V - 2))) := by
    intro hA h1 h2
    by_cases hb : blkXL V (cHi U V) (sx, sy) (tx, ty)
    · exact Or.inr (blkXL_pos h1 h2 hne (by omega) (by omega) hb)
    · exact Or.inl ⟨_, peelx_mem (cHi_good hU hA),
        peelxL_valid (cHi_good hU hA) hev hsh.2.2.1 hV h1 h2 hb⟩
  have tY1 : cLo V U ≤ cHi V U → cLo V U ≤ sy → cLo V U ≤ ty →
      (∃ w ∈ wCands U V, wValid lp U V (sx, sy) (tx, ty) w) ∨
      ((sy = cLo V U ∧ (sx = 1 ∨ sx = U - 1 ∨ sx = U - 2)) ∨
        (ty = cLo V U ∧ (tx = 1 ∨ tx = U - 1 ∨ tx = U - 2))) := by
    intro hB h1 h2
    by_cases hb : blkYT U (cLo V U) (sx, sy) (tx, ty)
    · exact Or.inr (blkYT_pos h1 h2 hne hb)
    · exact Or.inl ⟨_, peely_mem (cLo_good hV hB),
        peelyT_valid (cLo_good hV hB) hev hsh.2.2.2 hU h1 h2 hb⟩
  have tY2 : cLo V U ≤ cHi V U → sy < cHi V U → ty < cHi V U →
      (∃ w ∈ wCands U V, wValid lp U V (sx, sy) (tx, ty) w) ∨
      ((sy = cHi V U - 1 ∧ (sx = 0 ∨ sx = 1 ∨ sx = U - 2)) ∨
        (ty = cHi V U - 1 ∧ (tx = 0 ∨ tx = 1 ∨ tx = U - 2))) := by
    intro hB h1 h2
    by_cases hb : blkYB U (cHi V U) (sx, sy) (tx, ty)
    · exact Or.inr (blkYB_pos h1 h2 hne (by omega) (by omega) hb)
    · exact Or.inl ⟨_, peely_mem (cHi_good hV hB),
        peelyB_valid (cHi_good hV hB) hev hsh.2.2.2 hU h1 h2 hb⟩
  by_contra hno
  have pX1 := fun a b c => (tX1 a b c).resolve_left hno
  have pX2 := fun a b c => (tX2 a b c).resolve_left hno
  have pY1 := fun a b c => (tY1 a b c).resolve_left hno
  have pY2 := fun a b c => (tY2 a b c).resolve_left hno
  clear tX1 tX2 tY1 tY2 hno
  by_cases hA : cLo U V ≤ cHi U V
  · have nx1 := nX _ (cLo_good hU hA)
    have nx2 := nX _ (cHi_good hU hA)
    have bx1 := good_bounds (cLo_good hU hA)
    have bx2 := good_bounds (cHi_good hU hA)
    by_cases hB : cLo V U ≤ cHi V U
    · have ny1 := nY _ (cLo_good hV hB)
      have ny2 := nY _ (cHi_good hV hB)
      have by1 := good_bounds (cLo_good hV hB)
      have by2 := good_bounds (cHi_good hV hB)
      have two := good_two hU hV hsh.2.2.1 hsh.2.2.2 hA hB
      have q1 := pX1 hA
      have q2 := pX2 hA
      have q3 := pY1 hB
      have q4 := pY2 hB
      clear pX1 pX2 pY1 pY2 nX nY hi
      omega
    · have sp := good_spread hV hU hsh.2.2.2 hsh.2.2.1 hB
      have hN : cNx U V ≤ cHi U V := by omega
      have nxN := nX _ (cNx_good hU hN)
      have lt := cLo_lt_cNx U V
      have q1 := pX1 hA
      have q2 := pX2 hA
      clear pX1 pX2 pY1 pY2 nX nY hi
      omega
  · have sp := good_spread hU hV hsh.2.2.1 hsh.2.2.2 hA
    have lt := cLo_lt_cNx V U
    have hB : cLo V U ≤ cHi V U := by omega
    have ny1 := nY _ (cLo_good hV hB)
    have ny2 := nY _ (cHi_good hV hB)
    have by1 := good_bounds (cLo_good hV hB)
    have by2 := good_bounds (cHi_good hV hB)
    have nyN := nY _ (cNx_good hV (by omega))
    have q3 := pY1 hB
    have q4 := pY2 hB
    clear pX1 pX2 pY1 pY2 nX nY hi
    omega

end StGilbert.Two
