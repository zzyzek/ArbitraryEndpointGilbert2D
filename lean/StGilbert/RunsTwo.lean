/-
SPDX-License-Identifier: CC0-1.0
Dedicated to the public domain under CC0 1.0 Universal.
-/
import StGilbert.RunsOne
import StGilbert.TwoTSound
import StGilbert.RunsWAll

/-!
# Straight runs of the both-interior construction

Block bounds (moves) of the W results and of the T paths:

* W results: first path (from `s` to a port) `RBP 18 27 17 8`, second path
  (from a port to `t`) `RBP 17 27 18 8`, the bounds of one-interior jobs;
  stored covers have every block at most 8 moves (`wTabT_runs`, from the
  kernel check `tabW_runs`).
* T paths: every block at most 36 moves (`tCan_runs`): a sep joins two
  one-interior paths (17 + 1 + 17).
-/

namespace StGilbert.Two

/-! ## One-interior jobs -/

theorem oneJob_runs_true {B : Box} {p e : Cell} {P : List Cell} (h : oneJob B p e true = some P) :
    RBP 11 16 10 5 P := by
  unfold oneJob at h
  by_cases hc : Compat B p e
  · simp only [hc, ↓reduceIte, Option.map_eq_some_iff] at h
    obtain ⟨P0, h0, rfl⟩ := h
    exact rbp_reverse (onePath_runs h0)
  · simp [hc] at h

theorem oneJob_runs_false {B : Box} {p e : Cell} {P : List Cell} (h : oneJob B p e false = some P) :
    RBP 10 16 11 5 P := by
  unfold oneJob at h
  by_cases hc : Compat B p e
  · simp only [hc, ↓reduceIte, Option.map_eq_some_iff, Bool.false_eq_true] at h
    obtain ⟨P0, h0, rfl⟩ := h
    exact onePath_runs h0
  · simp [hc] at h

theorem oneJob_ne_true {B : Box} {p e : Cell} {P : List Cell} (h : oneJob B p e true = some P) :
    P ≠ [] := (cover1_facts (oneJob_true h)).1

theorem oneJob_ne_false {B : Box} {p e : Cell} {P : List Cell} (h : oneJob B p e false = some P) :
    P ≠ [] := (cover1_facts (oneJob_false h)).1

/-! ## W jobs -/

/-- The block bounds of W results. -/
def GoodWR (goW : Bool → ℕ → ℕ → Cell → Cell → Cell → Cell → Option ZRes) : Prop :=
  ∀ lp U V s t pa pb z, goW lp U V s t pa pb = some z → RBP 11 16 10 5 z.1 ∧ RBP 10 16 11 5 z.2.1

theorem wcover_facts {U V : ℕ} {s t pa pb : Cell} {z : ZRes} (h : WCover U V s t pa pb z) :
    z.1 ≠ [] ∧ z.2.1 ≠ [] ∧ z.1.IsChain Adj ∧ z.2.1.IsChain Adj ∧
      (∀ p ∈ z.1, (boxO U V).mem p) ∧ (∀ p ∈ z.2.1, (boxO U V).mem p) := by
  unfold WCover zJ at h
  exact cover2_facts h

/-- A stored move word whose blocks have at most 5 moves gives a path whose
blocks have at most 5 moves. -/
theorem rbp5_decode {n : ℕ} {p : Cell} {m : ℕ} (hc : (decode n p m).IsChain Adj)
    (hok : runFast 5 (digits n m) = true) : RBP 5 5 5 5 (decode n p m) := by
  have hi : ∀ x ∈ digits n m, ∀ y ∈ digits n m, dv4 x = dv4 y → x = y :=
    fun x hx y hy h => dv4_inj (digits_lt hx) (digits_lt hy) h
  unfold RBP
  rw [dirs_decode hc]
  exact rb_of_run (run_map hi (runFast_sound hok))

/-- Every stored row value passes `runE` (from `tabW_runs`). -/
theorem wRow_runE {lp : Bool} {U V : ℕ} {a b : Cell} {e : ℕ × ℕ × Bool × ℕ × ℕ × ℕ}
    (hU : U < 64) (hV : V < 64) (he : wRow lp U V a b = some e) : runE U V e = true := by
  unfold wRow at he
  obtain ⟨rows, hr, he⟩ := Option.bind_eq_some_iff.1 he
  obtain ⟨l1, l2, hl, -⟩ := List.lookup_eq_some_iff.1 hr
  obtain ⟨r1, r2, hl2, -⟩ := List.lookup_eq_some_iff.1 he
  have hmem : ((if lp then 4096 else 0) + U * 64 + V, rows) ∈ TwoLeafData.tabW := by
    rw [hl]; simp
  have hk := List.all_eq_true.1 tabW_runs _ hmem
  simp only [wRunKey] at hk
  have hrow : (key5 a b, e) ∈ rows := by rw [hl2]; simp
  have h2 := List.all_eq_true.1 hk _ hrow
  have e1 : ((if lp then 4096 else 0) + U * 64 + V) % 4096 / 64 = U := by split <;> omega
  have e2 : ((if lp then 4096 else 0) + U * 64 + V) % 64 = V := by split <;> omega
  rw [e1, e2] at h2
  exact h2

theorem wTab1_runs {lp : Bool} {U V : ℕ} {a b pa pb : Cell} {z : ZRes} (hU : U < 64)
    (hV : V < 64) (h : wTab1 lp U V a b pa pb = some z) :
    RBP 5 5 5 5 z.1 ∧ RBP 5 5 5 5 z.2.1 := by
  unfold wTab1 at h
  obtain ⟨e, he, h⟩ := Option.bind_eq_some_iff.1 h
  have hr := wRow_runE hU hV he
  unfold wTabE at h
  obtain ⟨-, -, c1, c2, -, -⟩ := wcover_facts (wChk_sound h)
  simp only [runE, Bool.and_eq_true] at hr
  unfold wChk at h
  split_ifs at h
  all_goals
    cases h
    exact ⟨rbp5_decode c1 hr.1.1, rbp5_decode c2 hr.1.2⟩

/-- Stored covers: every block has at most 5 moves. -/
theorem wTabT_runs {lp : Bool} {U V : ℕ} {s t pa pb : Cell} {z : ZRes} (hsm : wSmall U V)
    (h : wTabT lp U V s t pa pb = some z) : RBP 5 5 5 5 z.1 ∧ RBP 5 5 5 5 z.2.1 := by
  have hU : U < 64 := by unfold wSmall at hsm; omega
  have hV : V < 64 := by unfold wSmall at hsm; omega
  unfold wTabT at h
  split_ifs at h
  · obtain ⟨z0, h0, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨r1, r2⟩ := wTab1_runs hU hV h0
    exact ⟨rbp_reverse r2, rbp_reverse r1⟩
  · exact wTab1_runs hU hV h

section
variable {goW : Bool → ℕ → ℕ → Cell → Cell → Cell → Cell → Option ZRes}

/-- A peel: the child's first path, then the corner job reversed. -/
theorem w1_xc {P Q : List Cell} (hP : RBP 11 16 10 5 P) (hQ : RunInv Q) (h1 : P ≠ [])
    (h2 : Q ≠ []) : RBP 11 16 10 5 (P ++ Q) :=
  (rbp_xc hP hQ h1 h2).mono (by omega) (by omega) (by omega) (by omega)

/-- A peel: the corner job, then the child's second path. -/
theorem w2_cx {P Q : List Cell} (hP : RunInv P) (hQ : RBP 10 16 11 5 Q) (h1 : P ≠ [])
    (h2 : Q ≠ []) : RBP 10 16 11 5 (P ++ Q) :=
  (rbp_cx hP hQ h1 h2).mono (by omega) (by omega) (by omega) (by omega)

theorem wRun_runs (hg : GoodW goW) (hgr : GoodWR goW) {lp : Bool} {U V : ℕ} {s t pa pb : Cell}
    {w : WStep} {z : ZRes} (h : wRun goW lp U V s t pa pb w = some z) :
    RBP 11 16 10 5 z.1 ∧ RBP 10 16 11 5 z.2.1 := by
  cases w with
  | sepx c =>
    simp only [wRun] at h
    split_ifs at h with hsc
    · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨P1, h1, P2, h2, rfl⟩ := h
      exact ⟨(oneJob_runs_true h1).mono (by omega) (by omega) (by omega) (by omega),
        (oneJob_runs_false h2).mono (by omega) (by omega) (by omega) (by omega)⟩
    · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨P1, h1, P2, h2, rfl⟩ := h
      exact ⟨(oneJob_runs_true h1).mono (by omega) (by omega) (by omega) (by omega),
        (oneJob_runs_false h2).mono (by omega) (by omega) (by omega) (by omega)⟩
  | sepy r =>
    simp only [wRun] at h
    split_ifs at h with hsr
    · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨P1, h1, P2, h2, rfl⟩ := h
      exact ⟨(oneJob_runs_true h1).mono (by omega) (by omega) (by omega) (by omega),
        (oneJob_runs_false h2).mono (by omega) (by omega) (by omega) (by omega)⟩
    · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨P1, h1, P2, h2, rfl⟩ := h
      exact ⟨(oneJob_runs_true h1).mono (by omega) (by omega) (by omega) (by omega),
        (oneJob_runs_false h2).mono (by omega) (by omega) (by omega) (by omega)⟩
  | peelx c =>
    simp only [wRun] at h
    split_ifs at h with hsc
    · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, wBack] at h
      obtain ⟨PR, hPR, ⟨z1, z2, f⟩, hz0, rfl⟩ := h
      have rR := cGo_runs hPR
      obtain ⟨r1, r2⟩ := hgr _ _ _ _ _ _ _ _ hz0
      obtain ⟨n1, n2, -⟩ := wcover_facts (hg _ _ _ _ _ _ _ _ hz0)
      have t1 := rbp_translate r1 (c, 0)
      have t2 := rbp_translate r2 (c, 0)
      have n1' : z1.map (tr (c, 0)) ≠ [] := by simpa using n1
      have n2' : z2.map (tr (c, 0)) ≠ [] := by simpa using n2
      cases f
      · exact ⟨t1, w2_cx rR t2 rR.ne_nil n2'⟩
      · exact ⟨w1_xc t1 rR.reverse n1' (reverse_ne_nil rR.ne_nil), t2⟩
    · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨PR, hPR, ⟨z1, z2, f⟩, hz0, rfl⟩ := h
      have rR := cGo_runs hPR
      obtain ⟨r1, r2⟩ := hgr _ _ _ _ _ _ _ _ hz0
      obtain ⟨n1, n2, -⟩ := wcover_facts (hg _ _ _ _ _ _ _ _ hz0)
      cases f
      · exact ⟨w1_xc r1 rR.reverse n1 (reverse_ne_nil rR.ne_nil), r2⟩
      · exact ⟨r1, w2_cx rR r2 rR.ne_nil n2⟩
  | peely r =>
    simp only [wRun] at h
    split_ifs at h with hsr
    · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, wBack] at h
      obtain ⟨PR, hPR, ⟨z1, z2, f⟩, hz0, rfl⟩ := h
      have rR := cGo_runs hPR
      obtain ⟨r1, r2⟩ := hgr _ _ _ _ _ _ _ _ hz0
      obtain ⟨n1, n2, -, -, m1, m2⟩ := wcover_facts (hg _ _ _ _ _ _ _ _ hz0)
      have t1 := rbp_fto (k := (lp, lp)) r1 m1
      have t2 := rbp_fto (k := (lp, lp)) r2 m2
      have n1' : z1.map (fto ⟨0, r, U, V - r⟩ (lp, lp) (!lp)) ≠ [] := by simpa using n1
      have n2' : z2.map (fto ⟨0, r, U, V - r⟩ (lp, lp) (!lp)) ≠ [] := by simpa using n2
      cases f
      · exact ⟨t1, w2_cx rR t2 rR.ne_nil n2'⟩
      · exact ⟨w1_xc t1 rR.reverse n1' (reverse_ne_nil rR.ne_nil), t2⟩
    · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨PR, hPR, ⟨z1, z2, f⟩, hz0, rfl⟩ := h
      have rR := cGo_runs hPR
      obtain ⟨r1, r2⟩ := hgr _ _ _ _ _ _ _ _ hz0
      obtain ⟨n1, n2, -⟩ := wcover_facts (hg _ _ _ _ _ _ _ _ hz0)
      cases f
      · exact ⟨r1, w2_cx rR r2 rR.ne_nil n2⟩
      · exact ⟨w1_xc r1 rR.reverse n1 (reverse_ne_nil rR.ne_nil), r2⟩

theorem wCan_runs (hg : GoodW goW) (hgr : GoodWR goW) {lp : Bool} {U V : ℕ} {s t pa pb : Cell}
    {z : ZRes} (h : wCan goW lp U V s t pa pb = some z) :
    RBP 11 16 10 5 z.1 ∧ RBP 10 16 11 5 z.2.1 := by
  unfold wCan at h
  by_cases hgd : wGuard lp U V s t pa pb
  · simp only [hgd, not_true_eq_false, ↓reduceIte] at h
    split at h
    · rename_i z0 heq
      split_ifs at heq with hsm
      cases h
      obtain ⟨r1, r2⟩ := wTabT_runs hsm heq
      exact ⟨r1.mono (by omega) (by omega) (by omega) (by omega),
        r2.mono (by omega) (by omega) (by omega) (by omega)⟩
    · split_ifs at h
      split at h
      · exact wRun_runs hg hgr h
      · exact absurd h (by simp)
  · simp [hgd] at h

end

theorem wGo_runs : ∀ n, GoodWR (wGo n)
  | 0 => fun _ _ _ _ _ _ _ _ h => by simp [wGo] at h
  | n + 1 => fun _ _ _ _ _ _ _ _ h => wCan_runs (wGo_sound n) (wGo_runs n) h

/-! ## T steps -/

theorem tSep_runs {U V : ℕ} {s t : Cell} {c j : ℕ} {P : List Cell}
    (h : tSep U V s t c j = some P) : RunLE 21 (dirs P) := by
  unfold tSep at h
  split_ifs at h with h1 h2
  · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨P1, hP1, P2, hP2, rfl⟩ := h
    exact ((rbp_xx (oneJob_runs_true hP1) (oneJob_runs_false hP2) (oneJob_ne_true hP1)
      (oneJob_ne_false hP2)).mono (le_refl _) (by omega) (le_refl _) (le_refl _)).2.1
  · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨P1, hP1, P2, hP2, rfl⟩ := h
    exact ((rbp_xx (oneJob_runs_true hP1) (oneJob_runs_false hP2) (oneJob_ne_true hP1)
      (oneJob_ne_false hP2)).mono (le_refl _) (by omega) (le_refl _) (le_refl _)).2.1

/-- A W path, two corner jobs, a W path. -/
theorem zoom_join {P1 A B P2 : List Cell} (h1 : RBP 11 16 10 5 P1) (hA : RunInv A) (hB : RunInv B)
    (h2 : RBP 10 16 11 5 P2) (n1 : P1 ≠ []) (n2 : P2 ≠ []) : RunLE 21 (dirs (P1 ++ A ++ B ++ P2)) := by
  have x := rbp_cx hB h2 hB.ne_nil n2
  have y := rbp_cx hA x hA.ne_nil (append_ne_nil hB.ne_nil)
  have d := rbp_xx h1 y n1 (append_ne_nil hA.ne_nil)
  simpa only [List.append_assoc] using (d.mono (le_refl _) (by omega) (le_refl _) (le_refl _)).2.1

theorem tZoom_runs {n U V : ℕ} {s t : Cell} {c r : ℕ} {sp a : Bool} {P : List Cell}
    (h : tZoom n U V s t c r sp a = some P) : RunLE 21 (dirs P) := by
  by_cases hin : s.1 < c ∧ s.2 < r ∧ t.1 < c ∧ t.2 < r
  swap
  · simp [tZoom, hin] at h
  cases sp
  · simp only [tZoom, hin, and_self, not_true_eq_false, ↓reduceIte, Option.bind_eq_some_iff,
      Option.map_eq_some_iff] at h
    obtain ⟨P1, hP1, P2, hP2, ⟨z1, z2, f⟩, hz, rfl⟩ := h
    have rA := cGo_runs hP1
    have rB := cGo_runs hP2
    obtain ⟨r1, r2⟩ := wGo_runs n _ _ _ _ _ _ _ _ hz
    obtain ⟨n1, n2, -⟩ := wcover_facts (wGo_sound n _ _ _ _ _ _ _ _ hz)
    cases f
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact zoom_join r1 rA rB r2 n1 n2
    · simp only [↓reduceIte]
      exact zoom_join r1 rB.reverse rA.reverse r2 n1 n2
  · simp only [tZoom, hin, and_self, not_true_eq_false, ↓reduceIte, Bool.true_eq_false,
      Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨P1, hP1, P2, hP2, ⟨z1, z2, f⟩, hz, rfl⟩ := h
    have rA := cGo_runs hP1
    have rB := cGo_runs hP2
    obtain ⟨r1, r2⟩ := wGo_runs n _ _ _ _ _ _ _ _ hz
    obtain ⟨n1, n2, -⟩ := wcover_facts (wGo_sound n _ _ _ _ _ _ _ _ hz)
    cases f
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact zoom_join r1 rB.reverse rA.reverse r2 n1 n2
    · simp only [↓reduceIte]
      exact zoom_join r1 rA rB r2 n1 n2

theorem tUturn_runs {U V : ℕ} {s t : Cell} {c r : ℕ} {a : Bool} {P : List Cell}
    (h : tUturn U V s t c r a = some P) : RunLE 21 (dirs P) := by
  by_cases hin : c ≤ s.1 ∧ c ≤ t.1
  swap
  · simp [tUturn, hin] at h
  simp only [tUturn, hin, and_self, not_true_eq_false, ↓reduceIte, Option.bind_eq_some_iff] at h
  obtain ⟨PC, hPC, h⟩ := h
  have rC := cGo_runs hPC
  by_cases h1 : s.2 < r ∧ r ≤ t.2
  · simp only [h1, and_self, ↓reduceIte, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨P0, hP0, P1, hP1, rfl⟩ := h
    have x := rbp_cx rC (oneJob_runs_false hP1) rC.ne_nil (oneJob_ne_false hP1)
    have d := rbp_xx (oneJob_runs_true hP0) x (oneJob_ne_true hP0) (append_ne_nil rC.ne_nil)
    simpa only [List.append_assoc] using (d.mono (le_refl _) (by omega) (le_refl _) (le_refl _)).2.1
  by_cases h2 : t.2 < r ∧ r ≤ s.2
  · have h1' : ¬ (s.2 < r ∧ r ≤ t.2) := h1
    simp only [h1', h2, and_self, ↓reduceIte, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨P1, hP1, P0, hP0, rfl⟩ := h
    have x := rbp_cx rC.reverse (oneJob_runs_false hP0) (reverse_ne_nil rC.ne_nil) (oneJob_ne_false hP0)
    have d := rbp_xx (oneJob_runs_true hP1) x (oneJob_ne_true hP1) (append_ne_nil (reverse_ne_nil rC.ne_nil))
    simpa only [List.append_assoc] using (d.mono (le_refl _) (by omega) (le_refl _) (le_refl _)).2.1
  · simp [h1, h2] at h

theorem tRun_runs {n U V : ℕ} {s t : Cell} {st : TStep} {P : List Cell}
    (h : tRun n U V s t st = some P) : RunLE 21 (dirs P) := by
  unfold tRun at h
  obtain ⟨Q, hQ, rfl⟩ := Option.map_eq_some_iff.1 h
  have hr : RunLE 21 (dirs Q) ∧ ∀ p ∈ Q, (boxO (fU (boxO U V) st.frame.2) (fV (boxO U V) st.frame.2)).mem p := by
    cases st with
    | sep sw c j => exact ⟨tSep_runs hQ, (cover1_facts (tSep_sound hQ)).2.2⟩
    | zoom k c r sp a => exact ⟨tZoom_runs hQ, (cover1_facts (tZoom_sound (wGo_sound n) hQ)).2.2⟩
    | uturn k sw c r a => exact ⟨tUturn_runs hQ, (cover1_facts (tUturn_sound hQ)).2.2⟩
  rw [dirs_map (fun x hx y hy => dvec_fto (hr.2 x hx) (hr.2 y hy))]
  exact run_map (fun x _ y _ e => fdir_inj _ _ e) hr.1

/-- **Runs of the T job**: every block of a path `tCan` returns has at most
21 moves. -/
theorem tCan_runs {U V : ℕ} {s t : Cell} {P : List Cell} (h : tCan U V s t = some P) :
    RunLE 21 (dirs P) := by
  unfold tCan at h
  split_ifs at h with hm
  obtain ⟨st, -, hst⟩ := List.exists_of_findSome?_eq_some h
  exact tRun_runs hst

end StGilbert.Two
