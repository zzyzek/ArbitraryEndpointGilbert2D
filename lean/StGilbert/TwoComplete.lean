/-
SPDX-License-Identifier: CC0-1.0
Dedicated to the public domain under CC0 1.0 Universal.
-/
import StGilbert.TwoFin

/-!
# Both ends interior: completeness of a W step

`WOK goW lp U V s t`: some ports (`IsPA`, `IsPB`) make `goW` return a
result. For a valid step of an `InvW` job: a sep has ports compatible with
both one-interior jobs (`onePath_complete`); a peel's child satisfies `InvW`
in its frame, and parent ports can be chosen that induce any given child
ports, the corner job being valid for all of them. So `WOK` of the child
gives `WOK` of the parent.
-/

namespace StGilbert.Two

def IsPA (U : ℕ) (p : Cell) : Prop := p = (U - 1, 0) ∨ p = (U - 1, 1)

def IsPB (lp : Bool) (V : ℕ) (p : Cell) : Prop := p = (0, V - 1) ∨ p = wB1 lp V

/-- Some ports give a result. -/
def WOK (goW : Bool → ℕ → ℕ → Cell → Cell → Cell → Cell → Option ZRes) (lp : Bool) (U V : ℕ)
    (s t : Cell) : Prop :=
  ∃ pa pb, IsPA U pa ∧ IsPB lp V pb ∧ (goW lp U V s t pa pb).isSome

/-! ## Choosing ports by colour -/

theorem pa_of_col (U : ℕ) (k : ℕ) (hk : k < 2) : ∃ pa, IsPA U pa ∧ col pa = k := by
  unfold IsPA col
  by_cases h : (U - 1 + 0) % 2 = k
  · exact ⟨(U - 1, 0), Or.inl rfl, h⟩
  · exact ⟨(U - 1, 1), Or.inr rfl, by simp only at h ⊢; omega⟩

theorem pb_of_col (lp : Bool) (V : ℕ) (hV : 2 ≤ V) (k : ℕ) (hk : k < 2) :
    ∃ pb, IsPB lp V pb ∧ col pb = k := by
  unfold IsPB col wB1
  by_cases h : (0 + (V - 1)) % 2 = k
  · exact ⟨(0, V - 1), Or.inl rfl, h⟩
  · cases lp
    · exact ⟨(1, V - 1), Or.inr rfl, by simp only at h ⊢; omega⟩
    · exact ⟨(0, V - 2), Or.inr rfl, by simp only at h ⊢; omega⟩

theorem col_lt (p : Cell) : col p < 2 := by unfold col; omega

/-- `pickC` with the colour of `a` picks `a`, with the colour of `b ≠ col a`
picks `b`. -/
theorem pickC_of_col {a b : Cell} {k : ℕ} (hab : col a ≠ col b) :
    (col a = k → pickC a b k = a) ∧ (col b = k → pickC a b k = b) := by
  unfold pickC
  constructor
  · intro h; simp [h]
  · intro h; have : col a ≠ k := by omega
    simp [this]

theorem even_iff {w h : ℕ} : w * h % 2 = 0 ↔ ¬ (w % 2 = 1 ∧ h % 2 = 1) := by
  rw [Nat.mul_mod]
  rcases Nat.mod_two_eq_zero_or_one w with h1 | h1 <;>
    rcases Nat.mod_two_eq_zero_or_one h with h2 | h2 <;> simp [h1, h2]

/-! ## Sep steps -/

theorem oneJob_isSome {B : Box} {p e : Cell} {toP : Bool} (h : InvS B p e) :
    (oneJob B p e toP).isSome := by
  unfold oneJob
  simp only [h.2.2.2.1, ↓reduceIte]
  obtain ⟨P, hP⟩ := Option.isSome_iff_exists.1 (onePath_complete h)
  simp [hP]

/-- A port for a one-interior job on a part: even part, the other colour
than the end; odd part, the corner colour (which the end has). -/
theorem compat_choice {x0 y0 w h : ℕ} {e : Cell} (hc : evenB ⟨x0, y0, w, h⟩ ∨ col e = (x0 + y0) % 2)
    (k : ℕ) (hk : k = if w * h % 2 = 0 then 1 - col e else (x0 + y0) % 2) (p : Cell) (hp : col p = k) :
    Compat ⟨x0, y0, w, h⟩ p e := by
  unfold Compat
  unfold evenB at hc
  simp only at hc ⊢
  have he := col_lt e
  by_cases hev : w * h % 2 = 0
  · simp only [hev, ↓reduceIte] at hk
    have := even_iff.1 hev
    exact ⟨fun h => absurd h this, fun _ => by omega⟩
  · simp only [hev, ↓reduceIte] at hk
    have h2 : w % 2 = 1 ∧ h % 2 = 1 := by
      by_contra hn; exact hev (even_iff.2 hn)
    have hce : col e = (x0 + y0) % 2 := hc.resolve_left hev
    exact ⟨fun _ => ⟨by omega, hce⟩, fun hn => absurd h2 hn⟩

theorem nearC_pb {lp : Bool} {x0 w V : ℕ} {pb : Cell} (hV : 4 ≤ V) (hw : 2 ≤ w) (hx : x0 = 0)
    (hpb : IsPB lp V pb) : NearC ⟨x0, 0, w, V⟩ (false, true) pb := by
  subst hx
  unfold IsPB wB1 at hpb
  unfold NearC Box.mem
  rcases hpb with rfl | h
  · simp only [cond]; omega
  · cases lp <;> simp only [Bool.false_eq_true, ↓reduceIte] at h <;> subst h <;> simp only [cond] <;> omega

theorem nearC_pb' {lp : Bool} {y0 w h V : ℕ} {pb : Cell} (hV : y0 + h = V) (hh : 3 ≤ h) (hw : 2 ≤ w)
    (hpb : IsPB lp V pb) : NearC ⟨0, y0, w, h⟩ (false, true) pb := by
  unfold IsPB wB1 at hpb
  unfold NearC Box.mem
  rcases hpb with rfl | hq
  · simp only [cond]; omega
  · cases lp <;> simp only [Bool.false_eq_true, ↓reduceIte] at hq <;> subst hq <;> simp only [cond] <;> omega

theorem nearC_pa {x0 w y0 h U : ℕ} {pa : Cell} (hU : x0 + w = U) (hw : 1 ≤ w) (hh : 2 ≤ h) (hy : y0 = 0)
    (hpa : IsPA U pa) : NearC ⟨x0, y0, w, h⟩ (true, false) pa := by
  subst hy
  unfold IsPA at hpa
  unfold NearC Box.mem
  rcases hpa with rfl | rfl <;> simp only [cond] <;> omega

theorem ne_pb {lp : Bool} {V : ℕ} {e pb : Cell} (h1 : e ≠ (0, V - 1)) (h2 : e ≠ wB1 lp V)
    (hpb : IsPB lp V pb) : e ≠ pb := by
  rcases hpb with rfl | rfl <;> assumption

theorem ne_pa {U : ℕ} {e pa : Cell} (h1 : e ≠ (U - 1, 0)) (h2 : e ≠ (U - 1, 1))
    (hpa : IsPA U pa) : e ≠ pa := by
  rcases hpa with rfl | rfl <;> assumption

/-! ## Children of peels satisfy `InvW` -/

theorem trapAt_tr {c : ℕ} {p : Cell} {sx sy tx ty : ℕ} (hs : c ≤ sx) (ht : c ≤ tx) (hp : c ≤ p.1) :
    trapAt (p.1 - c, p.2) (sx - c, sy) (tx - c, ty) ↔ trapAt p (sx, sy) (tx, ty) := by
  unfold trapAt Adj
  simp only
  omega

/-- A corner `q` whose neighbours inside the part are `n1` and a cell the
ends avoid is not between the ends. -/
theorem not_trap_two {q s t n1 n2 : Cell} (hne : s ≠ t) (h2s : s ≠ n2) (h2t : t ≠ n2)
    (hn : ∀ e : Cell, Adj e q → e = s ∨ e = t → e = n1 ∨ e = n2) : ¬ trapAt q s t := by
  rintro ⟨hs, ht⟩
  rcases hn s hs (Or.inl rfl) with h | h
  · rcases hn t ht (Or.inr rfl) with h' | h'
    · exact hne (h.trans h'.symm)
    · exact h2t h'
  · exact h2s h

/-- Peel in x, ends right of `c`: the right part, translated by `c`, is an
`InvW` job of layout P. -/
theorem peelxR_child {lp : Bool} {U V : ℕ} {s t : Cell} {c : ℕ}
    (hv : wValid lp U V s t (.peelx c)) (hsc : c ≤ s.1) (hi : InvW lp U V s t) :
    InvW true (U - c) V (s.1 - c, s.2) (t.1 - c, t.2) := by
  obtain ⟨sx, sy⟩ := s
  obtain ⟨tx, ty⟩ := t
  obtain ⟨hsh, hev, hs, ht, hne, hs1, hs2, hs3, hs4, ht1, ht2, ht3, ht4, htr, hinf⟩ := hi
  simp only [wValid] at hv
  obtain ⟨hsd, hL, hR, heL, heR, hx⟩ := hv
  simp only at hsc hsd
  simp only [hsc, ↓reduceIte] at hx
  obtain ⟨a1, a2, a3, a4, a5⟩ := hx
  have htc : c ≤ tx := hsd.1 hsc
  simp only [ShapeOK, evenB, boxO, Box.mem] at hsh hev hs ht hL hR heL heR
  have hU : c + 4 ≤ U := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [ShapeOK, boxO]; omega
  · simpa only [evenB, boxO] using heR
  · simp only [boxO, Box.mem]; omega
  · simp only [boxO, Box.mem]; omega
  · intro e; simp only [Prod.mk.injEq] at e; exact hne (Prod.ext (by omega) (by omega))
  · intro e; simp only [Prod.mk.injEq] at e; exact hs1 (Prod.ext (by simp only; omega) (by simp only; omega))
  · intro e; simp only [Prod.mk.injEq] at e; exact hs2 (Prod.ext (by simp only; omega) (by simp only; omega))
  · intro e; simp only [Prod.mk.injEq] at e; exact a1 (Prod.ext (by simp only; omega) (by simp only; omega))
  · intro e; simp only [wB1, ↓reduceIte, Prod.mk.injEq] at e
    exact a2 (Prod.ext (by simp only; omega) (by simp only; omega))
  · intro e; simp only [Prod.mk.injEq] at e; exact ht1 (Prod.ext (by simp only; omega) (by simp only; omega))
  · intro e; simp only [Prod.mk.injEq] at e; exact ht2 (Prod.ext (by simp only; omega) (by simp only; omega))
  · intro e; simp only [Prod.mk.injEq] at e; exact a3 (Prod.ext (by simp only; omega) (by simp only; omega))
  · intro e; simp only [wB1, ↓reduceIte, Prod.mk.injEq] at e
    exact a4 (Prod.ext (by simp only; omega) (by simp only; omega))
  · unfold wTrap
    rintro (h | h | h | h)
    · exact a5 ((trapAt_tr (p := (c, 0)) hsc htc le_rfl).1 (by simpa using h))
    · exact htr (Or.inr (Or.inl ((trapAt_tr (p := (U - 1, 0)) hsc htc (by simp only; omega)).1
        (by have : U - 1 - c = U - c - 1 := by omega
            simpa [this] using h))))
    · refine not_trap_two (n1 := (1, V - 1)) (n2 := (0, V - 2)) ?_ ?_ ?_ ?_ h
      · intro e; simp only [Prod.mk.injEq] at e; exact hne (Prod.ext (by omega) (by omega))
      · intro e; simp only [Prod.mk.injEq] at e; exact a2 (Prod.ext (by simp only; omega) (by simp only; omega))
      · intro e; simp only [Prod.mk.injEq] at e; exact a4 (Prod.ext (by simp only; omega) (by simp only; omega))
      · rintro ⟨ex, ey⟩ ha he
        unfold Adj at ha
        simp only [Prod.mk.injEq] at ha he ⊢
        omega
    · exact htr (Or.inr (Or.inr (Or.inr ((trapAt_tr (p := (U - 1, V - 1)) hsc htc (by simp only; omega)).1
        (by have : U - 1 - c = U - c - 1 := by omega
            simpa [this] using h)))))
  · unfold wInf; simp

theorem prod_ne {a b x y : ℕ} (h : ¬ (a = x ∧ b = y)) : ((a, b) : Cell) ≠ (x, y) := by
  intro e; simp only [Prod.mk.injEq] at e; exact h e

theorem prod_ne' {a b x y : ℕ} (h : ((a, b) : Cell) ≠ (x, y)) : ¬ (a = x ∧ b = y) := by
  intro e; exact h (by rw [e.1, e.2])

/-- Peel in x, ends left of `c`: the left part is an `InvW` job of the same
layout (new port A at `(c-1, 0)`). -/
theorem peelxL_child {lp : Bool} {U V : ℕ} {s t : Cell} {c : ℕ}
    (hv : wValid lp U V s t (.peelx c)) (hsc : ¬ c ≤ s.1) (hi : InvW lp U V s t) :
    InvW lp c V s t := by
  obtain ⟨sx, sy⟩ := s
  obtain ⟨tx, ty⟩ := t
  obtain ⟨hsh, hev, hs, ht, hne, hs1, hs2, hs3, hs4, ht1, ht2, ht3, ht4, htr, hinf⟩ := hi
  simp only [wValid] at hv
  obtain ⟨hsd, hL, hR, heL, heR, hx⟩ := hv
  simp only at hsc hsd
  simp only [hsc, ↓reduceIte] at hx
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hx
  have htc : ¬ c ≤ tx := fun e => hsc (hsd.2 e)
  simp only [ShapeOK, evenB, boxO, Box.mem] at hsh hev hs ht hL hR heL heR
  refine ⟨?_, ?_, ?_, ?_, hne, a1, a2, hs3, hs4, a3, a4, ht3, ht4, ?_, a6⟩
  · simp only [ShapeOK, boxO]; omega
  · simpa only [evenB, boxO] using heL
  · simp only [boxO, Box.mem]; omega
  · simp only [boxO, Box.mem]; omega
  · unfold wTrap at htr ⊢
    rintro (h | h | h | h)
    · exact htr (Or.inl h)
    · refine not_trap_two (n1 := (c - 2, 0)) (n2 := (c - 1, 1)) hne a2 a4 ?_ h
      rintro ⟨ex, ey⟩ ha he
      unfold Adj at ha
      rcases he with he | he <;> simp only [Prod.mk.injEq] at ha he ⊢ <;> omega
    · exact htr (Or.inr (Or.inr (Or.inl h)))
    · exact a5 h

/-- Peel in y, ends below `r`: the bottom part is an `InvW` job of layout O
(new port B at `(0, r-1)`). -/
theorem peelyB_child {lp : Bool} {U V : ℕ} {s t : Cell} {r : ℕ}
    (hv : wValid lp U V s t (.peely r)) (hsr : ¬ r ≤ s.2) (hi : InvW lp U V s t) :
    InvW false U r s t := by
  obtain ⟨sx, sy⟩ := s
  obtain ⟨tx, ty⟩ := t
  obtain ⟨hsh, hev, hs, ht, hne, hs1, hs2, hs3, hs4, ht1, ht2, ht3, ht4, htr, hinf⟩ := hi
  simp only [wValid] at hv
  obtain ⟨hsd, hL, hR, heL, heR, hx⟩ := hv
  simp only at hsr hsd
  simp only [hsr, ↓reduceIte] at hx
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hx
  have htr' : ¬ r ≤ ty := fun e => hsr (hsd.2 e)
  simp only [ShapeOK, evenB, boxO, Box.mem] at hsh hev hs ht hL hR heL heR
  refine ⟨?_, ?_, ?_, ?_, hne, hs1, hs2, a1, ?_, ht1, ht2, a3, ?_, ?_, a6⟩
  · simp only [ShapeOK, boxO]; omega
  · simpa only [evenB, boxO] using heL
  · simp only [boxO, Box.mem]; omega
  · simp only [boxO, Box.mem]; omega
  · simpa only [wB1, Bool.false_eq_true, ↓reduceIte] using a2
  · simpa only [wB1, Bool.false_eq_true, ↓reduceIte] using a4
  · unfold wTrap at htr ⊢
    rintro (h | h | h | h)
    · exact htr (Or.inl h)
    · exact htr (Or.inr (Or.inl h))
    · refine not_trap_two (n1 := (0, r - 2)) (n2 := (1, r - 1)) hne a2 a4 ?_ h
      rintro ⟨ex, ey⟩ ha he
      unfold Adj at ha
      rcases he with he | he <;> simp only [Prod.mk.injEq] at ha he ⊢ <;> omega
    · exact a5 h

theorem cell_ne {a b x y : ℕ} {p q : Cell} (hp : p = (a, b)) (hq : q = (x, y)) (h : p ≠ q)
    {a' b' x' y' : ℕ} (hpq : a' = x' ∧ b' = y' → a = x ∧ b = y) : ((a', b') : Cell) ≠ (x', y') := by
  intro e; simp only [Prod.mk.injEq] at e; subst hp hq
  exact h (by rw [(hpq e).1, (hpq e).2])

/-- Peel in y, ends above `r`, layout O: the top part, transposed, is an
`InvW` job of layout P on `(V - r) × U`. -/
theorem peelyT_childO {U V : ℕ} {sx sy tx ty : ℕ} {r : ℕ}
    (hv : wValid false U V (sx, sy) (tx, ty) (.peely r)) (hsr : r ≤ sy)
    (hi : InvW false U V (sx, sy) (tx, ty)) :
    InvW true (V - r) U (sy - r, sx) (ty - r, tx) := by
  obtain ⟨hsh, hev, hs, ht, hne, hs1, hs2, hs3, hs4, ht1, ht2, ht3, ht4, htr, hinf⟩ := hi
  simp only [wValid] at hv
  obtain ⟨hsd, hL, hR, heL, heR, hx⟩ := hv
  simp only [hsr, ↓reduceIte] at hx
  obtain ⟨a1, a2, a3, a4, a5, -⟩ := hx
  have htr' : r ≤ ty := hsd.1 hsr
  simp only [ShapeOK, evenB, boxO, Box.mem] at hsh hev hs ht hL hR heL heR
  simp only [wB1, Bool.false_eq_true, ↓reduceIte] at hs4 ht4
  unfold wTrap at htr
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [ShapeOK, boxO]; omega
  · simp only [evenB, boxO]; rw [Nat.mul_comm]; simpa using heR
  · simp only [boxO, Box.mem]; omega
  · simp only [boxO, Box.mem]; omega
  · exact cell_ne rfl rfl hne (by omega)
  · exact cell_ne rfl rfl hs3 (by omega)
  · exact cell_ne rfl rfl hs4 (by omega)
  · exact cell_ne rfl rfl a1 (by omega)
  · simp only [wB1, ↓reduceIte]; exact cell_ne rfl rfl a2 (by omega)
  · exact cell_ne rfl rfl ht3 (by omega)
  · exact cell_ne rfl rfl ht4 (by omega)
  · exact cell_ne rfl rfl a3 (by omega)
  · simp only [wB1, ↓reduceIte]; exact cell_ne rfl rfl a4 (by omega)
  · unfold wTrap
    rintro (h | h | h | h)
    · apply a5; unfold trapAt Adj at h ⊢; simp only at h ⊢; omega
    · apply htr; right; right; left; unfold trapAt Adj at h ⊢; simp only at h ⊢; omega
    · have e2 := prod_ne' a2
      have e4 := prod_ne' a4
      have en := prod_ne' hne
      unfold trapAt Adj at h; simp only at h; omega
    · apply htr; right; right; right; unfold trapAt Adj at h ⊢; simp only at h ⊢; omega
  · unfold wInf; simp

/-- Peel in y, ends above `r`, layout P: the top part, turned by a half
turn, is an `InvW` job of layout O on `U × (V - r)`. -/
theorem peelyT_childP {U V : ℕ} {sx sy tx ty : ℕ} {r : ℕ}
    (hv : wValid true U V (sx, sy) (tx, ty) (.peely r)) (hsr : r ≤ sy)
    (hi : InvW true U V (sx, sy) (tx, ty)) :
    InvW false U (V - r) (U - 1 - sx, V - 1 - sy) (U - 1 - tx, V - 1 - ty) := by
  obtain ⟨hsh, hev, hs, ht, hne, hs1, hs2, hs3, hs4, ht1, ht2, ht3, ht4, htr, hinf⟩ := hi
  simp only [wValid] at hv
  obtain ⟨hsd, hL, hR, heL, heR, hx⟩ := hv
  simp only [hsr, ↓reduceIte] at hx
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hx
  have htr' : r ≤ ty := hsd.1 hsr
  simp only [ShapeOK, evenB, boxO, Box.mem] at hsh hev hs ht hL hR heL heR
  simp only [wB1, ↓reduceIte] at hs4 ht4
  unfold wTrap at htr
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, a6 trivial⟩
  · simp only [ShapeOK, boxO]; omega
  · simpa only [evenB, boxO] using heR
  · simp only [boxO, Box.mem]; omega
  · simp only [boxO, Box.mem]; omega
  · exact cell_ne rfl rfl hne (by omega)
  · exact cell_ne rfl rfl hs3 (by omega)
  · exact cell_ne rfl rfl hs4 (by omega)
  · exact cell_ne rfl rfl a1 (by omega)
  · simp only [wB1, Bool.false_eq_true, ↓reduceIte]; exact cell_ne rfl rfl a2 (by omega)
  · exact cell_ne rfl rfl ht3 (by omega)
  · exact cell_ne rfl rfl ht4 (by omega)
  · exact cell_ne rfl rfl a3 (by omega)
  · simp only [wB1, Bool.false_eq_true, ↓reduceIte]; exact cell_ne rfl rfl a4 (by omega)
  · unfold wTrap
    rintro (h | h | h | h)
    · apply htr; right; right; right; unfold trapAt Adj at h ⊢; simp only at h ⊢; omega
    · apply htr; right; right; left; unfold trapAt Adj at h ⊢; simp only at h ⊢; omega
    · have e2 := prod_ne' a2
      have e4 := prod_ne' a4
      have en := prod_ne' hne
      unfold trapAt Adj at h; simp only at h; omega
    · apply a5; unfold trapAt Adj at h ⊢; simp only at h ⊢; omega

section Steps
variable {goW : Bool → ℕ → ℕ → Cell → Cell → Cell → Cell → Option ZRes}

theorem sepx_ok {lp : Bool} {U V : ℕ} {s t : Cell} {c : ℕ} (hv : wValid lp U V s t (.sepx c))
    (hi : InvW lp U V s t) :
    ∃ pa pb, IsPA U pa ∧ IsPB lp V pb ∧ (wRun goW lp U V s t pa pb (.sepx c)).isSome := by
  obtain ⟨hsh, -, hs, ht, -, hs1, hs2, hs3, hs4, ht1, ht2, ht3, ht4, -, -⟩ := hi
  simp only [wValid] at hv
  obtain ⟨⟨hi1, hi2⟩, hL, hR, hcL, hcR⟩ := hv
  have hL' := hL
  have hR' := hR
  simp only [ShapeOK, boxO, Box.mem] at hsh hs ht hL hR
  have kb := fun e : Cell => (show (if c * V % 2 = 0 then 1 - col e else (0 + 0) % 2) < 2 by
    have := col_lt e; split_ifs <;> omega)
  have ka := fun e : Cell => (show (if (U - c) * V % 2 = 0 then 1 - col e else (c + 0) % 2) < 2 by
    have := col_lt e; split_ifs <;> omega)
  by_cases hsc : s.1 < c
  · have htc : c ≤ t.1 := hi1 hsc
    simp only [loEnd, hsc, decide_true, ↓reduceIte] at hcL hcR
    obtain ⟨pb, hpb, hcb⟩ := pb_of_col lp V (by omega) _ (kb s)
    obtain ⟨pa, hpa, hca⟩ := pa_of_col U _ (ka t)
    refine ⟨pa, pb, hpa, hpb, ?_⟩
    have cL := compat_choice (x0 := 0) (y0 := 0) (w := c) (h := V) (e := s) hcL _ rfl pb hcb
    have cR := compat_choice (x0 := c) (y0 := 0) (w := U - c) (h := V) (e := t) hcR _ rfl pa hca
    have iL : InvS ⟨0, 0, c, V⟩ pb s :=
      ⟨hL', by simp only [Box.mem]; omega, ne_pb hs3 hs4 hpb, cL,
        ⟨(false, true), nearC_pb (by omega) (by omega) rfl hpb⟩⟩
    have iR : InvS ⟨c, 0, U - c, V⟩ pa t :=
      ⟨hR', by simp only [Box.mem]; omega, ne_pa ht1 ht2 hpa, cR,
        ⟨(true, false), nearC_pa (by omega) (by omega) (by omega) rfl hpa⟩⟩
    simp only [wRun, hsc, ↓reduceIte]
    obtain ⟨P1, h1⟩ := Option.isSome_iff_exists.1 (oneJob_isSome (toP := true) iL)
    obtain ⟨P2, h2⟩ := Option.isSome_iff_exists.1 (oneJob_isSome (toP := false) iR)
    simp [h1, h2]
  · have htc : t.1 < c := by
      by_contra hn; exact hsc (hi2 (by omega))
    simp only [loEnd, hsc, decide_false, Bool.false_eq_true, ↓reduceIte] at hcL hcR
    obtain ⟨pb, hpb, hcb⟩ := pb_of_col lp V (by omega) _ (kb t)
    obtain ⟨pa, hpa, hca⟩ := pa_of_col U _ (ka s)
    refine ⟨pa, pb, hpa, hpb, ?_⟩
    have cL := compat_choice (x0 := 0) (y0 := 0) (w := c) (h := V) (e := t) hcL _ rfl pb hcb
    have cR := compat_choice (x0 := c) (y0 := 0) (w := U - c) (h := V) (e := s) hcR _ rfl pa hca
    have iL : InvS ⟨0, 0, c, V⟩ pb t :=
      ⟨hL', by simp only [Box.mem]; omega, ne_pb ht3 ht4 hpb, cL,
        ⟨(false, true), nearC_pb (by omega) (by omega) rfl hpb⟩⟩
    have iR : InvS ⟨c, 0, U - c, V⟩ pa s :=
      ⟨hR', by simp only [Box.mem]; omega, ne_pa hs1 hs2 hpa, cR,
        ⟨(true, false), nearC_pa (by omega) (by omega) (by omega) rfl hpa⟩⟩
    simp only [wRun, hsc, ↓reduceIte]
    obtain ⟨P1, h1⟩ := Option.isSome_iff_exists.1 (oneJob_isSome (toP := true) iR)
    obtain ⟨P2, h2⟩ := Option.isSome_iff_exists.1 (oneJob_isSome (toP := false) iL)
    simp [h1, h2]

theorem sepy_ok {lp : Bool} {U V : ℕ} {s t : Cell} {r : ℕ} (hv : wValid lp U V s t (.sepy r))
    (hi : InvW lp U V s t) :
    ∃ pa pb, IsPA U pa ∧ IsPB lp V pb ∧ (wRun goW lp U V s t pa pb (.sepy r)).isSome := by
  obtain ⟨hsh, -, hs, ht, -, hs1, hs2, hs3, hs4, ht1, ht2, ht3, ht4, -, -⟩ := hi
  simp only [wValid] at hv
  obtain ⟨⟨hi1, hi2⟩, hL, hR, hcL, hcR⟩ := hv
  have hL' := hL
  have hR' := hR
  simp only [ShapeOK, boxO, Box.mem] at hsh hs ht hL hR
  have ka := fun e : Cell => (show (if U * r % 2 = 0 then 1 - col e else (0 + 0) % 2) < 2 by
    have := col_lt e; split_ifs <;> omega)
  have kb := fun e : Cell => (show (if U * (V - r) % 2 = 0 then 1 - col e else (0 + r) % 2) < 2 by
    have := col_lt e; split_ifs <;> omega)
  by_cases hsr : s.2 < r
  · have htr : r ≤ t.2 := hi1 hsr
    simp only [loEnd, hsr, decide_true, ↓reduceIte] at hcL hcR
    obtain ⟨pa, hpa, hca⟩ := pa_of_col U _ (ka s)
    obtain ⟨pb, hpb, hcb⟩ := pb_of_col lp V (by omega) _ (kb t)
    refine ⟨pa, pb, hpa, hpb, ?_⟩
    have cB := compat_choice (x0 := 0) (y0 := 0) (w := U) (h := r) (e := s) hcL _ rfl pa hca
    have cT := compat_choice (x0 := 0) (y0 := r) (w := U) (h := V - r) (e := t)
      (by simpa using hcR) _ rfl pb hcb
    have iB : InvS ⟨0, 0, U, r⟩ pa s :=
      ⟨hL', by simp only [Box.mem]; omega, ne_pa hs1 hs2 hpa, cB,
        ⟨(true, false), nearC_pa (by omega) (by omega) (by omega) rfl hpa⟩⟩
    have iT : InvS ⟨0, r, U, V - r⟩ pb t :=
      ⟨hR', by simp only [Box.mem]; omega, ne_pb ht3 ht4 hpb, cT,
        ⟨(false, true), nearC_pb' (by omega) (by omega) (by omega) hpb⟩⟩
    simp only [wRun, hsr, ↓reduceIte]
    obtain ⟨P1, h1⟩ := Option.isSome_iff_exists.1 (oneJob_isSome (toP := true) iB)
    obtain ⟨P2, h2⟩ := Option.isSome_iff_exists.1 (oneJob_isSome (toP := false) iT)
    simp [h1, h2]
  · have htr : t.2 < r := by
      by_contra hn; exact hsr (hi2 (by omega))
    simp only [loEnd, hsr, decide_false, Bool.false_eq_true, ↓reduceIte] at hcL hcR
    obtain ⟨pa, hpa, hca⟩ := pa_of_col U _ (ka t)
    obtain ⟨pb, hpb, hcb⟩ := pb_of_col lp V (by omega) _ (kb s)
    refine ⟨pa, pb, hpa, hpb, ?_⟩
    have cB := compat_choice (x0 := 0) (y0 := 0) (w := U) (h := r) (e := t) hcL _ rfl pa hca
    have cT := compat_choice (x0 := 0) (y0 := r) (w := U) (h := V - r) (e := s)
      (by simpa using hcR) _ rfl pb hcb
    have iB : InvS ⟨0, 0, U, r⟩ pa t :=
      ⟨hL', by simp only [Box.mem]; omega, ne_pa ht1 ht2 hpa, cB,
        ⟨(true, false), nearC_pa (by omega) (by omega) (by omega) rfl hpa⟩⟩
    have iT : InvS ⟨0, r, U, V - r⟩ pb s :=
      ⟨hR', by simp only [Box.mem]; omega, ne_pb hs3 hs4 hpb, cT,
        ⟨(false, true), nearC_pb' (by omega) (by omega) (by omega) hpb⟩⟩
    simp only [wRun, hsr, ↓reduceIte]
    obtain ⟨P1, h1⟩ := Option.isSome_iff_exists.1 (oneJob_isSome (toP := true) iT)
    obtain ⟨P2, h2⟩ := Option.isSome_iff_exists.1 (oneJob_isSome (toP := false) iB)
    simp [h1, h2]

theorem cGo_isSome {B : Box} {a b : Cell} (h : Inv1 B a b) : (cGo B a b).isSome := by
  unfold cGo; simp [h]

theorem compat_even {B : Box} {a b : Cell} (he : evenB B) (h : col a ≠ col b) : Compat B a b := by
  unfold evenB at he
  unfold Compat
  exact ⟨fun h2 => absurd h2 (even_iff.1 he), fun _ => h⟩

theorem col_pickC {a b : Cell} {k : ℕ} (hab : col a ≠ col b) (hk : k < 2) : col (pickC a b k) = k := by
  unfold pickC
  split_ifs with h
  · exact h
  · have := col_lt a; have := col_lt b; omega

theorem peelxR_ok {lp : Bool} {U V : ℕ} {s t : Cell} {c : ℕ} (hv : wValid lp U V s t (.peelx c))
    (hsc : c ≤ s.1) (hi : InvW lp U V s t)
    (hc : WOK goW true (U - c) V (s.1 - c, s.2) (t.1 - c, t.2)) :
    ∃ pa pb, IsPA U pa ∧ IsPB lp V pb ∧ (wRun goW lp U V s t pa pb (.peelx c)).isSome := by
  obtain ⟨pa', pb', hpa', hpb', hsome⟩ := hc
  have hsh := hi.1
  simp only [wValid] at hv
  obtain ⟨-, hL, hR, heL, heR, -⟩ := hv
  have hL' := hL
  simp only [ShapeOK, boxO] at hsh hL hR
  have hpb2 : pb'.1 = 0 ∧ (pb'.2 = V - 1 ∨ pb'.2 = V - 2) := by
    unfold IsPB wB1 at hpb'; rcases hpb' with rfl | rfl <;> simp
  obtain ⟨pb, hpb, hcb⟩ := pb_of_col lp V (by omega) (col (c, pb'.2)) (col_lt _)
  refine ⟨(U - 1, pa'.2), pb, ?_, hpb, ?_⟩
  · unfold IsPA at hpa' ⊢; rcases hpa' with rfl | rfl <;> simp
  have hnp : pickC (c, V - 1) (c, V - 2) (col pb) = (c, pb'.2) := by
    have hd : col ((c, V - 1) : Cell) ≠ col ((c, V - 2) : Cell) := by unfold col; simp only; omega
    rcases hpb2.2 with h | h
    · exact (pickC_of_col hd).1 (by rw [hcb, h])  |>.trans (by rw [h])
    · exact (pickC_of_col hd).2 (by rw [hcb, h]) |>.trans (by rw [h])
  have hinv : Inv1 ⟨0, 0, c, V⟩ pb (c - 1, pb'.2) := by
    refine ⟨hL', compat_even heL ?_, (false, true), (true, true), by simp,
      nearC_pb (by omega) (by omega) rfl hpb, ?_⟩
    · rw [hcb]; unfold col; simp only; omega
    · unfold NearC Box.mem; simp only [cond]; omega
  obtain ⟨PR, hPR⟩ := Option.isSome_iff_exists.1 (cGo_isSome hinv)
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 hsome
  simp only [wRun, hsc, ↓reduceIte, hnp] at hPR ⊢
  simp only [hPR, Option.bind_some]
  rw [show ((U - c - 1, pa'.2) : Cell) = pa' from by
        unfold IsPA at hpa'; rcases hpa' with rfl | rfl <;> simp,
      show ((0 : ℕ), pb'.2) = pb' from Prod.ext hpb2.1.symm rfl, hz]
  simp

theorem peelxL_ok {lp : Bool} {U V : ℕ} {s t : Cell} {c : ℕ} (hv : wValid lp U V s t (.peelx c))
    (hsc : ¬ c ≤ s.1) (hi : InvW lp U V s t) (hc : WOK goW lp c V s t) :
    ∃ pa pb, IsPA U pa ∧ IsPB lp V pb ∧ (wRun goW lp U V s t pa pb (.peelx c)).isSome := by
  obtain ⟨pa', pb', hpa', hpb', hsome⟩ := hc
  have hsh := hi.1
  simp only [wValid] at hv
  obtain ⟨-, hL, hR, heL, heR, -⟩ := hv
  have hR' := hR
  simp only [ShapeOK, boxO] at hsh hL hR
  have hpa2 : pa'.1 = c - 1 ∧ (pa'.2 = 0 ∨ pa'.2 = 1) := by
    unfold IsPA at hpa'; rcases hpa' with rfl | rfl <;> simp
  obtain ⟨pa, hpa, hca⟩ := pa_of_col U (col (c - 1, pa'.2)) (col_lt _)
  refine ⟨pa, pb', hpa, hpb', ?_⟩
  have hnp : pickC (c - 1, 0) (c - 1, 1) (col pa) = pa' := by
    have hd : col ((c - 1, 0) : Cell) ≠ col ((c - 1, 1) : Cell) := by unfold col; simp only; omega
    rcases hpa2.2 with h | h
    · rw [(pickC_of_col hd).1 (by rw [hca, h])]; exact Prod.ext hpa2.1.symm h.symm
    · rw [(pickC_of_col hd).2 (by rw [hca, h])]; exact Prod.ext hpa2.1.symm h.symm
  have hinv : Inv1 ⟨c, 0, U - c, V⟩ pa (c, pa'.2) := by
    refine ⟨hR', compat_even heR ?_, (true, false), (false, false), by simp,
      nearC_pa (by omega) (by omega) (by omega) rfl hpa, ?_⟩
    · rw [hca]; unfold col; simp only; omega
    · unfold NearC Box.mem; simp only [cond]; omega
  obtain ⟨PR, hPR⟩ := Option.isSome_iff_exists.1 (cGo_isSome hinv)
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 hsome
  simp only [wRun, hsc, ↓reduceIte, hnp] at hPR ⊢
  simp only [hPR, Option.bind_some, hz]
  simp

theorem peelyB_ok {lp : Bool} {U V : ℕ} {s t : Cell} {r : ℕ} (hv : wValid lp U V s t (.peely r))
    (hsr : ¬ r ≤ s.2) (hi : InvW lp U V s t) (hc : WOK goW false U r s t) :
    ∃ pa pb, IsPA U pa ∧ IsPB lp V pb ∧ (wRun goW lp U V s t pa pb (.peely r)).isSome := by
  obtain ⟨pa', pb', hpa', hpb', hsome⟩ := hc
  have hsh := hi.1
  simp only [wValid] at hv
  obtain ⟨-, hL, hR, heL, heR, -⟩ := hv
  have hR' := hR
  simp only [ShapeOK, boxO] at hsh hL hR
  have hpb2 : pb'.2 = r - 1 ∧ (pb'.1 = 0 ∨ pb'.1 = 1) := by
    unfold IsPB wB1 at hpb'; rcases hpb' with rfl | rfl <;> simp
  obtain ⟨pb, hpb, hcb⟩ := pb_of_col lp V (by omega) (col (pb'.1, r - 1)) (col_lt _)
  refine ⟨pa', pb, by unfold IsPA at hpa' ⊢; exact hpa', hpb, ?_⟩
  have hnp : pickC (0, r - 1) (1, r - 1) (col pb) = pb' := by
    have hd : col ((0, r - 1) : Cell) ≠ col ((1, r - 1) : Cell) := by unfold col; simp only; omega
    rcases hpb2.2 with h | h
    · rw [(pickC_of_col hd).1 (by rw [hcb, h])]; exact Prod.ext h.symm hpb2.1.symm
    · rw [(pickC_of_col hd).2 (by rw [hcb, h])]; exact Prod.ext h.symm hpb2.1.symm
  have hinv : Inv1 ⟨0, r, U, V - r⟩ pb (pb'.1, r) := by
    refine ⟨hR', compat_even heR ?_, (false, true), (false, false), by simp,
      nearC_pb' (by omega) (by omega) (by omega) hpb, ?_⟩
    · rw [hcb]; unfold col; simp only; omega
    · unfold NearC Box.mem; simp only [cond]; omega
  obtain ⟨PR, hPR⟩ := Option.isSome_iff_exists.1 (cGo_isSome hinv)
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 hsome
  simp only [wRun, hsr, ↓reduceIte, hnp] at hPR ⊢
  simp only [hPR, Option.bind_some, hz]
  simp

theorem peelyT_ok {lp : Bool} {U V : ℕ} {s t : Cell} {r : ℕ} (hv : wValid lp U V s t (.peely r))
    (hsr : r ≤ s.2) (hi : InvW lp U V s t)
    (hc : WOK goW (!lp) (fU ⟨0, r, U, V - r⟩ (!lp)) (fV ⟨0, r, U, V - r⟩ (!lp))
      (ffr ⟨0, r, U, V - r⟩ (lp, lp) (!lp) s) (ffr ⟨0, r, U, V - r⟩ (lp, lp) (!lp) t)) :
    ∃ pa pb, IsPA U pa ∧ IsPB lp V pb ∧ (wRun goW lp U V s t pa pb (.peely r)).isSome := by
  obtain ⟨pa', pb', hpa', hpb', hsome⟩ := hc
  have hsh := hi.1
  simp only [wValid] at hv
  obtain ⟨-, hL, hR, heL, heR, -⟩ := hv
  have hL' := hL
  simp only [ShapeOK, boxO] at hsh hL hR
  -- the new port's first coordinate, from the child's port B
  have key : ∀ x : ℕ, (x = U - 1 ∨ x = U - 2) →
      ∃ pa, IsPA U pa ∧ pickC (U - 1, r) (U - 2, r) (col pa) = (x, r) := by
    intro x hx
    obtain ⟨pa, hpa, hca⟩ := pa_of_col U (col (x, r)) (col_lt _)
    refine ⟨pa, hpa, ?_⟩
    have hd : col ((U - 1, r) : Cell) ≠ col ((U - 2, r) : Cell) := by unfold col; simp only; omega
    rcases hx with rfl | rfl
    · exact (pickC_of_col hd).1 hca.symm
    · exact (pickC_of_col hd).2 hca.symm
  have hinv : ∀ pa x, IsPA U pa → (x = U - 1 ∨ x = U - 2) → col (x, r) = col pa →
      Inv1 ⟨0, 0, U, r⟩ pa (x, r - 1) := by
    intro pa x hpa hx hcx
    refine ⟨hL', compat_even heL ?_, (true, false), (true, true), by simp,
      nearC_pa (by omega) (by omega) (by omega) rfl hpa, ?_⟩
    · rw [← hcx]; unfold col; simp only; omega
    · unfold NearC Box.mem; simp only [cond]; omega
  cases lp
  · -- layout O: transpose
    simp only [Bool.not_false, fU, fV, ↓reduceIte] at hpa' hpb' hsome
    have hpa2 : pa'.1 = V - r - 1 ∧ (pa'.2 = 0 ∨ pa'.2 = 1) := by
      unfold IsPA at hpa'; rcases hpa' with rfl | rfl <;> simp
    have hpb2 : pb'.1 = 0 ∧ (pb'.2 = U - 1 ∨ pb'.2 = U - 2) := by
      unfold IsPB wB1 at hpb'; rcases hpb' with rfl | rfl <;> simp
    obtain ⟨pa, hpa, hnp⟩ := key pb'.2 hpb2.2
    refine ⟨pa, (pa'.2, V - 1), hpa, ?_, ?_⟩
    · unfold IsPB wB1; rcases hpa2.2 with h | h <;> simp [h]
    have hcx : col (pb'.2, r) = col pa := by
      have := congrArg col hnp
      rw [col_pickC (by unfold col; simp only; omega) (col_lt _)] at this
      exact this.symm
    obtain ⟨PR, hPR⟩ := Option.isSome_iff_exists.1 (cGo_isSome (hinv pa pb'.2 hpa hpb2.2 hcx))
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 hsome
    have e1 : ffr ⟨0, r, U, V - r⟩ (false, false) true (pa'.2, V - 1) = pa' := by
      simp only [ffr, cond, ↓reduceIte]; exact Prod.ext (by simp only; omega) rfl
    have e2 : ffr ⟨0, r, U, V - r⟩ (false, false) true (pb'.2, r) = pb' := by
      simp only [ffr, cond, ↓reduceIte]; exact Prod.ext (by simp only; omega) (by simp)
    simp only [wRun, hsr, ↓reduceIte, hnp] at hPR ⊢
    simp only [Bool.not_false, hPR, Option.bind_some, e1, e2, fU, fV, ↓reduceIte, hz]
    simp
  · -- layout P: half turn
    simp only [Bool.not_true, fU, fV, Bool.false_eq_true, ↓reduceIte] at hpa' hpb' hsome
    have hpa2 : pa'.1 = U - 1 ∧ (pa'.2 = 0 ∨ pa'.2 = 1) := by
      unfold IsPA at hpa'; rcases hpa' with rfl | rfl <;> simp
    have hpb2 : pb'.2 = V - r - 1 ∧ (pb'.1 = 0 ∨ pb'.1 = 1) := by
      unfold IsPB wB1 at hpb'; rcases hpb' with rfl | rfl <;> simp
    obtain ⟨pa, hpa, hnp⟩ := key (U - 1 - pb'.1) (by omega)
    refine ⟨pa, (0, V - 1 - pa'.2), hpa, ?_, ?_⟩
    · unfold IsPB wB1
      rcases hpa2.2 with h | h
      · left; exact Prod.ext rfl (by simp only; omega)
      · right; simp only [↓reduceIte]; exact Prod.ext rfl (by simp only; omega)
    have hcx : col (U - 1 - pb'.1, r) = col pa := by
      have := congrArg col hnp
      rw [col_pickC (by unfold col; simp only; omega) (col_lt _)] at this
      exact this.symm
    obtain ⟨PR, hPR⟩ := Option.isSome_iff_exists.1
      (cGo_isSome (hinv pa (U - 1 - pb'.1) hpa (by omega) hcx))
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 hsome
    have e1 : ffr ⟨0, r, U, V - r⟩ (true, true) false (0, V - 1 - pa'.2) = pa' := by
      simp only [ffr, cond, Bool.false_eq_true, ↓reduceIte]
      exact Prod.ext (by simp only; omega) (by simp only; omega)
    have e2 : ffr ⟨0, r, U, V - r⟩ (true, true) false (U - 1 - pb'.1, r) = pb' := by
      simp only [ffr, cond, Bool.false_eq_true, ↓reduceIte]
      exact Prod.ext (by simp only; omega) (by simp only; omega)
    simp only [wRun, hsr, ↓reduceIte, hnp] at hPR ⊢
    simp only [Bool.not_true, hPR, Option.bind_some, e1, e2, fU, fV, Bool.false_eq_true,
      ↓reduceIte, hz]
    simp

end Steps

end StGilbert.Two
