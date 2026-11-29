/-
SPDX-License-Identifier: CC0-1.0
Dedicated to the public domain under CC0 1.0 Universal.
-/
import StGilbert.OneFin
import StGilbert.OneLA
import StGilbert.OneLeafCheck
import StGilbert.GComplete

/-!
# One interior end: completeness

`onePath B π x` returns a path for every box with both sides at least 4 and
aspect at most 3, every `π` within distance 1 of a corner and every other
cell `x` of compatible colour. By induction on the fuel, with the job
invariants `InvS` (one path) and `InvZ` (two paths, with the look-ahead
colour condition `LA.fits`).
-/

namespace StGilbert

/-! ## Invariants -/

/-- The invariant of an S job. -/
def InvS (B : Box) (pi x : Cell) : Prop :=
  ShapeOK B ∧ B.mem x ∧ x ≠ pi ∧ Compat B pi x ∧ ∃ k, NearC B k pi

/-- An S job in the canonical frame (box at the origin, `π` next to `(0,0)`). -/
def InvSc (U V : ℕ) (pi x : Cell) : Prop :=
  ShapeOK (boxO U V) ∧ pi.1 + pi.2 ≤ 1 ∧ x.1 < U ∧ x.2 < V ∧ x ≠ pi ∧ Compat (boxO U V) pi x

/-- The colour condition a look-ahead value puts on the ports. -/
def LA.fits : LA → Cell → Cell → Cell → Cell → Prop
  | .H, pi, x, e1, e2 => col e1 ≠ col pi ∧ col e2 ≠ col x
  | .V, pi, x, e1, e2 => col e2 ≠ col pi ∧ col e1 ≠ col x
  | .leaf ok, _, _, _, _ => ok = true
  | .bad, _, _, _, _ => False

/-- The invariant of a Z job on the origin box `w × h` at fuel `n`. -/
def InvZ (n w h : ℕ) (pi x e1 e2 : Cell) : Prop :=
  ZGeo w h pi x ∧ e1 = pR w (col e1) ∧ e2 = pT h (col e2) ∧
    (laO n w h pi x (col e1) (col e2)).fits pi x e1 e2

/-! ## Colours of picked cells -/

theorem col_lt (p : Cell) : col p < 2 := Nat.mod_lt _ (by norm_num)

theorem col_pickC {a b : Cell} {k : ℕ} (hab : col a ≠ col b) (hk : k < 2) : col (pickC a b k) = k := by
  unfold pickC
  split_ifs with h
  · exact h
  · have := col_lt a; have := col_lt b; omega

theorem col_pR {w c : ℕ} (hc : c < 2) : col (pR w c) = c :=
  col_pickC (by unfold col; omega) hc

theorem col_pT {h c : ℕ} (hc : c < 2) : col (pT h c) = c :=
  col_pickC (by unfold col; omega) hc

theorem pR_mem (w c : ℕ) : pR w c = (w - 1, 0) ∨ pR w c = (w - 1, 1) := pickC_eq _ _ _

theorem pT_mem (h c : ℕ) : pT h c = (0, h - 1) ∨ pT h c = (1, h - 1) := pickC_eq _ _ _

theorem LA.fits_col {l : LA} {pi x e1 e2 e1' e2' : Cell} (h : l.fits pi x e1 e2)
    (h1 : col e1' = col e1) (h2 : col e2' = col e2) : l.fits pi x e1' e2' := by
  cases l <;> simp only [LA.fits] at h ⊢ <;> first | exact h | (rw [h1, h2]; exact h)

theorem col_swap (p : Cell) : col p.swap = col p := by
  unfold col; simp only [Prod.fst_swap, Prod.snd_swap]; omega

theorem LA.fits_flip {l : LA} {pi x e1 e2 : Cell} (h : l.fits pi.swap x.swap e2.swap e1.swap) :
    l.flip.fits pi x e1 e2 := by
  cases l <;> simp only [LA.flip, LA.fits, col_swap] at h ⊢ <;> exact h

/-! ## Corners and frames -/

theorem nearK_complete {B : Box} {p : Cell} (h : ∃ k, NearC B k p) :
    ∃ k, nearK B p = some k ∧ NearC B k p := by
  obtain ⟨k, hk⟩ := h
  have hs : (nearK B p).isSome := by
    unfold nearK
    rw [List.find?_isSome]
    refine ⟨k, ?_, by simpa using hk⟩
    obtain ⟨k1, k2⟩ := k
    cases k1 <;> cases k2 <;> simp
  obtain ⟨k', hk'⟩ := Option.isSome_iff_exists.1 hs
  exact ⟨k', hk', nearK_spec hk'⟩

theorem InvS.frame {B : Box} {pi x : Cell} {k : Bool × Bool} (h : InvS B pi x) (hk : NearC B k pi) :
    InvSc B.w B.h (ffr B k false pi) (ffr B k false x) := by
  obtain ⟨hs, hx, hne, ⟨hc1, hc2⟩, -⟩ := h
  obtain ⟨hpm, hpd⟩ := hk
  have hxm := ffr_mem (k := k) (sw := false) hx
  refine ⟨hs, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨k1, k2⟩ := k
    cases k1 <;> cases k2 <;> simp only [ffr, cond, Bool.false_eq_true, ↓reduceIte] at hpd ⊢ <;> omega
  · simpa [boxO, Box.mem, fU] using hxm.2.1
  · simpa [boxO, Box.mem, fV] using hxm.2.2.2
  · intro he
    apply hne
    rw [← fto_ffr (k := k) (sw := false) hx, ← fto_ffr (k := k) (sw := false) hpm, he]
  · unfold Box.mem at hx hpm
    obtain ⟨k1, k2⟩ := k
    obtain ⟨p1, p2⟩ := pi
    obtain ⟨a, b⟩ := x
    simp only [col] at hc1 hc2
    clear hpd hxm
    refine ⟨fun hh => ?_, fun hh => ?_⟩ <;> simp only [boxO] at hh <;>
      cases k1 <;> cases k2 <;> simp only [ffr, cond, col, boxO, Bool.false_eq_true, ↓reduceIte] at hpm hx ⊢ <;>
      omega

/-! ## Leaves -/

theorem toO_boxO {U V : ℕ} (p : Cell) : toO (boxO U V) p = p := by
  unfold toO boxO; simp

/-- A one-path leaf on the origin box, either orientation. -/
theorem leafG_boxO {U V : ℕ} {pi x : Cell} (h : InvSc U V pi x) (hl : sLeaf U V) :
    (leafG (boxO U V) pi x).isSome := by
  obtain ⟨⟨s1, s2, s3, s4⟩, hp, hx1, hx2, hne, hc⟩ := h
  simp only [boxO] at s1 s2 s3 s4
  by_cases hVU : V ≤ U
  · have hinv : InvG (boxO U V) pi x :=
      ⟨s1, s2, by simp only [aspOK, boxO]; omega, by simp [boxO, Box.mem]; omega, by simp [boxO, Box.mem]; omega,
        hne.symm, hc⟩
    obtain ⟨P, hP⟩ := leafG_some hinv hVU (by unfold gIsLeaf sLeaf at *; simp only [boxO] at *; omega)
    simp [hP]
  · have hc' : Compat ⟨0, 0, V, U⟩ pi.swap x.swap := by
      obtain ⟨c1, c2⟩ := hc
      refine ⟨fun hh => ?_, fun hh => ?_⟩
      · have := c1 (by simp only [boxO] at *; omega); simp only [col_swap, boxO] at this ⊢; omega
      · have := c2 (by simp only [boxO] at *; omega); simpa only [col_swap] using this
    obtain ⟨P, hP, hcov⟩ := leafRel_cover (w := V) (h := U) (a := pi.swap) (b := x.swap) (by omega) (by omega)
      (by unfold sLeaf at hl; omega) (by simp only [Prod.fst_swap, Prod.snd_swap]; omega)
      (by simp only [Prod.fst_swap, Prod.snd_swap]; omega)
      (fun he => hne (by simpa using (Prod.swap_injective he).symm)) hc'
    have hT := hcov.transpose
    simp only [List.map_cons, List.map_nil, Prod.swap_swap] at hT
    have hcb : coverB (boxO U V) [(pi, x)] [P.map Prod.swap] = true := coverB_complete hT
    unfold leafG leafCandG
    have hhw : ¬ (boxO U V).h ≤ (boxO U V).w := by simp only [boxO]; omega
    have heq : (P.map fun p : Cell => (p.2 + (boxO U V).x0, p.1 + (boxO U V).y0)) = P.map Prod.swap := by
      simp [boxO]
    have ht : ∀ p : Cell, (toO (boxO U V) p).swap = p.swap := fun p => by rw [toO_boxO]
    have hP' : leafRel (boxO U V).h (boxO U V).w pi.swap x.swap = some P := hP
    simp only [hhw, ↓reduceIte, ht, hP', Option.map_some, Option.bind_some, heq, hcb]
    rfl

/-! ## Plans exist -/

theorem compat_swap {U V : ℕ} {pi x : Cell} (hc : Compat (boxO U V) pi x) :
    Compat (boxO V U) pi.swap x.swap := by
  obtain ⟨c1, c2⟩ := hc
  refine ⟨fun hh => ?_, fun hh => ?_⟩
  · have := c1 (by simp only [boxO] at *; omega); simp only [col_swap, boxO] at this ⊢; omega
  · have := c2 (by simp only [boxO] at *; omega); simpa only [col_swap] using this

theorem sCands_flip {U V : ℕ} {s : SStep} (h : (false, s) ∈ sCands V U) : (true, s) ∈ sCands U V := by
  unfold sCands at h ⊢
  simp only [List.mem_append, List.mem_map, Prod.mk.injEq, Bool.false_eq_true, Bool.true_eq_false,
    true_and, false_and, exists_eq_right] at h ⊢
  tauto

theorem sPlan_some {U V : ℕ} {pi x : Cell} (h : InvSc U V pi x) (hl : ¬ sLeaf U V) :
    ∃ os, sPlan U V pi x = some os ∧ sValidO U V pi x os = true := by
  obtain ⟨hs, hp, hx1, hx2, hne, hc⟩ := h
  have hex : ∃ os ∈ sCands U V, sValidO U V pi x os = true := by
    by_cases hm : 10 ≤ min U V
    · have s' := hs
      simp only [ShapeOK, boxO] at s'
      by_cases hVU : V ≤ U
      · obtain ⟨s, hm1, hv⟩ := sTree hVU (by omega) (by omega) hp hx1 hx2 hc
        exact ⟨(false, s), hm1, by simp [sValidO, hv]⟩
      · obtain ⟨s, hm1, hv⟩ := sTree (U := V) (V := U) (by omega) (by omega) (by omega)
          (by simpa [Prod.fst_swap, Prod.snd_swap, Nat.add_comm] using hp)
          (by simpa using hx2) (by simpa using hx1) (compat_swap hc)
        exact ⟨(true, s), sCands_flip hm1, by simp [sValidO, hv]⟩
    · have hf := sFinOK_of hs (by omega) hl
      unfold sFinOK at hf
      simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
        List.any_eq_true] at hf
      have hpi : pi ∈ sPiCells := by
        obtain ⟨p1, p2⟩ := pi
        simp only at hp
        unfold sPiCells
        rcases (show (p1 = 0 ∧ p2 = 0) ∨ (p1 = 1 ∧ p2 = 0) ∨ (p1 = 0 ∧ p2 = 1) by omega) with
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      rcases hf pi hpi x (mem_cellsUV hx1 hx2) with h | h
      · exact absurd ⟨hne, hc⟩ h
      · exact h
  have hs' : (sPlan U V pi x).isSome := by
    unfold sPlan; rw [List.find?_isSome]
    obtain ⟨os, hos, hv⟩ := hex
    exact ⟨os, mem_sCandsOrd.2 hos, hv⟩
  obtain ⟨os, hos⟩ := Option.isSome_iff_exists.1 hs'
  exact ⟨os, hos, List.find?_some hos⟩

theorem zPlan_some {U V : ℕ} {pi x : Cell} (g : ZGeo U V pi x) (hVU : V ≤ U) (hl : ¬ zLeaf U V) :
    ∃ s, zPlan U V x = some s ∧ zValid U V x s := by
  have g' := g
  obtain ⟨hs, he, hp, hx1, hx2, hne, h1, h2, h3, h4, hc⟩ := g'
  have hex : ∃ s ∈ zCands U V, zValid U V x s := by
    by_cases hV : 10 ≤ V
    · have s' := hs
      simp only [ShapeOK, boxO] at s'
      have hev : (U * V) % 2 = 0 := he
      exact zTree hVU hV (by omega) hev hx1 hx2
    · have hf := zFinOK_of hs hVU (by omega) he hl
      unfold zFinOK at hf
      simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
        List.any_eq_true, decide_eq_true_eq] at hf
      rcases hf x (mem_cellsUV hx1 hx2) with h | h
      · exact absurd ⟨h1, h2, h3, h4⟩ h
      · exact h
  have hs' : (zPlan U V x).isSome := by
    unfold zPlan; rw [List.find?_isSome]
    obtain ⟨s, hm, hv⟩ := hex
    exact ⟨s, mem_zCandsOrd.2 hm, by simpa using hv⟩
  obtain ⟨s, hz⟩ := Option.isSome_iff_exists.1 hs'
  exact ⟨s, hz, by simpa using List.find?_some hz⟩

/-! ## Look-ahead facts -/

theorem laCan_notbad {go : ℕ → ℕ → Cell → Cell → ℕ → ℕ → LA} {U V : ℕ} {pi x : Cell} {c1 c2 : ℕ}
    (g : ZGeo U V pi x) (hVU : V ≤ U)
    (hgo : ∀ s, zValid U V x s → laRun go U V pi x c1 c2 s ≠ .bad) :
    laCan go U V pi x c1 c2 ≠ .bad := by
  unfold laCan
  split_ifs with hz
  · simp
  · obtain ⟨s, hs, hv⟩ := zPlan_some g hVU hz
    rw [hs]; exact hgo s hv

theorem ZGeo.size {w h : ℕ} {pi x : Cell} (g : ZGeo w h pi x) : 8 ≤ w + h := by
  obtain ⟨⟨s1, s2, -, -⟩, -⟩ := g; simp only [boxO] at s1 s2; omega

theorem laRun_notbad {go : ℕ → ℕ → Cell → Cell → ℕ → ℕ → LA} {U V : ℕ} {pi x : Cell} {c1 c2 : ℕ}
    {s : ZStep} (g : ZGeo U V pi x) (hv : zValid U V x s)
    (hgo : ∀ w h, ZGeo w h pi x → w + h + 4 ≤ U + V → go w h pi x c1 c2 ≠ .bad) :
    laRun go U V pi x c1 c2 s ≠ .bad := by
  have gc := g.child hv
  have sc := zValid_shape hv
  cases s with
  | hsplit r => simp [laRun]
  | vsplit c => simp [laRun]
  | zoom c r => exact hgo c r gc sc.2
  | vpeel c => exact hgo c V gc sc.2
  | hpeel r => exact hgo U r gc sc.2

theorem laO_notbad : ∀ (n w h : ℕ) (pi x : Cell) (c1 c2 : ℕ), ZGeo w h pi x → w + h ≤ n →
    laO n w h pi x c1 c2 ≠ .bad
  | 0, w, h, _, _, _, _, g, hn => by have := g.size; omega
  | n + 1, w, h, pi, x, c1, c2, g, hn => by
    unfold laO
    split_ifs with hw
    · have hb := laCan_notbad (go := laO n) (c1 := c2) (c2 := c1) g.swap (by omega)
        (fun s hv => laRun_notbad g.swap hv (fun w' h' g' hs => laO_notbad n _ _ _ _ _ _ g' (by omega)))
      intro hf; apply hb
      cases h' : laCan (laO n) h w pi.swap x.swap c2 c1 <;> simp_all [LA.flip]
    · exact laCan_notbad g (by omega)
        (fun s hv => laRun_notbad g hv (fun w' h' g' hs => laO_notbad n _ _ _ _ _ _ g' (by omega)))

/-- What a reached leaf satisfies. -/
def LeafOK (pi x : Cell) (k : LKey) : Prop :=
  ZGeo k.1 k.2.1 k.2.2.1 k.2.2.2.1 ∧ k.2.1 ≤ k.1 ∧ zLeaf k.1 k.2.1 ∧
    col k.2.2.1 = col pi ∧ col k.2.2.2.1 = col x

theorem lkCan_req {gk : ℕ → ℕ → Cell → Cell → Option LKey} {U V : ℕ} {pi x : Cell} {k : LKey}
    (g : ZGeo U V pi x) (hVU : V ≤ U)
    (hgk : ∀ w h k, ZGeo w h pi x → w + h + 4 ≤ U + V → gk w h pi x = some k → LeafOK pi x k)
    (h : lkCan gk U V pi x = some k) : LeafOK pi x k := by
  unfold lkCan at h
  split_ifs at h with hz
  · cases h; exact ⟨g, hVU, hz, rfl, rfl⟩
  · obtain ⟨s, hs, hv⟩ := zPlan_some g hVU hz
    rw [hs] at h
    have gc := g.child hv
    have sc := zValid_shape hv
    cases s with
    | hsplit r => simp [lkRun] at h
    | vsplit c => simp [lkRun] at h
    | zoom c r => exact hgk c r k gc sc.2 h
    | vpeel c => exact hgk c V k gc sc.2 h
    | hpeel r => exact hgk U r k gc sc.2 h

theorem laKey_req : ∀ (n w h : ℕ) (pi x : Cell) (k : LKey), ZGeo w h pi x → laKey n w h pi x = some k →
    LeafOK pi x k
  | 0, _, _, _, _, _, _, h => by simp [laKey] at h
  | n + 1, w, h, pi, x, k, g, hk => by
    unfold laKey at hk
    split_ifs at hk with hw
    · simp only [Option.map_eq_some_iff] at hk
      obtain ⟨k', hk', rfl⟩ := hk
      obtain ⟨g', h1, h2, h3, h4⟩ :=
        lkCan_req g.swap (by omega) (fun w' h' k'' g' _ e => laKey_req n w' h' _ _ k'' g' e) hk'
      refine ⟨g', h1, h2, ?_, ?_⟩
      · show col k'.2.2.1 = col pi; rw [h3, col_swap]
      · show col k'.2.2.2.1 = col x; rw [h4, col_swap]
    · exact lkCan_req g (by omega) (fun w' h' k'' g' _ e => laKey_req n w' h' _ _ k'' g' e) hk

/-- The two-path leaf table at a reached leaf (`opp` arrangement). -/
theorem leaf_table_opp {U V : ℕ} {pi x : Cell} (g : ZGeo U V pi x) (hVU : V ≤ U) (hl : zLeaf U V) :
    ∃ d < 2, (zLeafT true U V pi x (zPorts true U V pi x d).1 (zPorts true U V pi x d).2).isSome := by
  obtain ⟨⟨s1, s2, s3, s4⟩, he, hp, hx1, hx2, hne, h1, h2, h3, h4, hc⟩ := g
  simp only [boxO] at s1 s2 s3 s4
  have hall := zLeafOK_opp
  simp only [List.all_eq_true] at hall
  have hU : U ≤ 8 := by unfold zLeaf at hl; omega
  have hmem : (U, V) ∈ zLeafShapes true := by
    unfold zLeafShapes
    simp only [List.mem_filter, List.mem_flatMap, List.mem_range, List.mem_map, decide_eq_true_eq]
    exact ⟨⟨U, by omega, V, by omega, rfl⟩, s1, s2, he, hl, fun _ => hVU⟩
  have hok := hall _ hmem
  unfold zLeafOK at hok
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    List.any_eq_true] at hok
  have hpi : pi ∈ zPiCells := by
    obtain ⟨p1, p2⟩ := pi
    simp only at hp
    unfold zPiCells
    rcases (show (p1 = 0 ∧ p2 = 0) ∨ (p1 = 1 ∧ p2 = 0) ∨ (p1 = 0 ∧ p2 = 1) by omega) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  have hx : x ∈ zCellsUV U V := by
    unfold zCellsUV; simp only [List.mem_flatMap, List.mem_range, List.mem_map]
    exact ⟨x.2, hx2, x.1, hx1, rfl⟩
  rcases hok pi hpi x hx with h | ⟨d, hd, hs⟩
  · simp only [zLeafReq, zCand2, ↓reduceIte, ne_eq, not_and, not_imp] at h
    have := h hne h1 h2 h3 h4
    exact absurd (hc this.1) this.2
  · exact ⟨d, by simp at hd; omega, hs⟩

/-! ## Option helpers -/

theorem bind_isSome {α β : Type*} {o : Option α} {f : α → Option β} (h : o.isSome)
    (hf : ∀ a, o = some a → (f a).isSome) : (o.bind f).isSome := by
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 h
  rw [ha]; exact hf a ha

theorem map_isSome {α β : Type*} {o : Option α} {f : α → β} (h : o.isSome) : (o.map f).isSome := by
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 h
  rw [ha]; rfl

theorem orElse_isSome {α : Type*} {x : Option α} {y : Unit → Option α} (h : x.isSome ∨ (y ()).isSome) :
    (HOrElse.hOrElse x y).isSome := by
  cases x with
  | none => simpa using h
  | some u => rfl

theorem cGo_some {B : Box} {a b : Cell} (h : Inv1 B a b) : (cGo B a b).isSome := by
  unfold cGo; simp [h]

/-! ## Z steps succeed -/

section
variable {go : Box → Cell → Cell → Option (List Cell)}
  {goZ : Box → Cell → Cell → Cell → Cell → Option ZRes}

set_option maxHeartbeats 4000000 in
theorem zCan_complete {n U V : ℕ} {pi x E1 E2 : Cell}
    (hgo : ∀ B p y, InvS B p y → B.w + B.h < U + V → (go B p y).isSome)
    (hgoZ : ∀ w h p y e1 e2, InvZ n w h p y e1 e2 → w + h < U + V → (goZ ⟨0, 0, w, h⟩ p y e1 e2).isSome)
    (g : ZGeo U V pi x) (hVU : V ≤ U) (h1 : E1 = pR U (col E1)) (h2 : E2 = pT V (col E2))
    (hf : (laCan (laO n) U V pi x (col E1) (col E2)).fits pi x E1 E2) :
    (zCan go goZ U V pi x E1 E2).isSome := by
  have g0 := g
  obtain ⟨⟨s1, s2, s3, s4⟩, he, hp, hx1, hx2, hne, k1, k2, k3, k4, hc⟩ := g0
  simp only [boxO, evenB] at s1 s2 s3 s4 he
  have he' : U % 2 = 0 ∨ V % 2 = 0 := by
    rcases Nat.mod_two_eq_zero_or_one U with h | h
    · exact Or.inl h
    · right; rw [Nat.mul_mod, h, one_mul, Nat.mod_mod] at he; exact he
  have hE1 := pR_mem U (col E1)
  have hE2 := pT_mem V (col E2)
  rw [← h1] at hE1
  rw [← h2] at hE2
  unfold zCan
  unfold laCan at hf
  split_ifs at hf ⊢ with hz
  · simp only [LA.fits] at hf
    rw [h1, h2]; simpa using hf.symm
  · obtain ⟨s, hs, hv⟩ := zPlan_some g hVU hz
    rw [hs] at hf ⊢
    have gc := g.child hv
    obtain ⟨p1, p2⟩ := pi
    obtain ⟨a, b⟩ := x
    simp only [ne_eq, Prod.mk.injEq] at hp hx1 hx2 hne k1 k2 k3 k4 hc
    cases s with
    | hsplit r =>
      simp only [laRun, LA.fits] at hf
      simp only [zValid, zWide, ShapeOK, evenB_iff] at hv
      unfold zRun
      refine bind_isSome (cGo_some ⟨?_, ?_, (false, false), (true, false), by decide, ?_, ?_⟩) ?_
      · simp only [ShapeOK]; omega
      · refine ⟨fun hh => by simp only at hh; omega, fun _ => hf.1.symm⟩
      · simp only [NearC, Box.mem, cond]; omega
      · rcases hE1 with h | h <;> rw [h] <;> simp only [NearC, Box.mem, cond] <;> omega
      · intro A _
        refine map_isSome (hgo _ _ _ ⟨?_, ?_, ?_, ?_, (false, true), ?_⟩ (by simp only; omega))
        · simp only [ShapeOK]; omega
        · simp only [Box.mem]; omega
        · rcases hE2 with h | h <;> rw [h] <;> simp only [ne_eq, Prod.mk.injEq] <;> omega
        · refine ⟨fun hh => ?_, fun _ => hf.2⟩
          simp only at hh
          omega
        · rcases hE2 with h | h <;> rw [h] <;> simp only [NearC, Box.mem, cond] <;> omega
    | vsplit c =>
      simp only [laRun, LA.fits] at hf
      simp only [zValid, ShapeOK, evenB_iff] at hv
      unfold zRun
      refine bind_isSome (cGo_some ⟨?_, ?_, (false, false), (false, true), by decide, ?_, ?_⟩) ?_
      · simp only [ShapeOK]; omega
      · refine ⟨fun hh => by simp only at hh; omega, fun _ => hf.1.symm⟩
      · simp only [NearC, Box.mem, cond]; omega
      · rcases hE2 with h | h <;> rw [h] <;> simp only [NearC, Box.mem, cond] <;> omega
      · intro A _
        refine map_isSome (hgo _ _ _ ⟨?_, ?_, ?_, ?_, (true, false), ?_⟩ (by simp only; omega))
        · simp only [ShapeOK]; omega
        · simp only [Box.mem]; omega
        · rcases hE1 with h | h <;> rw [h] <;> simp only [ne_eq, Prod.mk.injEq] <;> omega
        · refine ⟨fun hh => ?_, fun _ => hf.2⟩
          simp only at hh
          omega
        · rcases hE1 with h | h <;> rw [h] <;> simp only [NearC, Box.mem, cond] <;> omega
    | zoom c r =>
      simp only [laRun] at hf
      simp only [zValid, zWide, ShapeOK, evenB_iff] at hv
      simp only at gc
      unfold zRun
      have cf1 : col (pickC (c - 1, 0) (c - 1, 1) (col E1)) = col E1 := col_pR (col_lt _)
      have cf2 : col (pickC (0, r - 1) (1, r - 1) (col E2)) = col E2 := col_pT (col_lt _)
      have mf1 : pickC (c - 1, 0) (c - 1, 1) (col E1) = (c - 1, 0) ∨
          pickC (c - 1, 0) (c - 1, 1) (col E1) = (c - 1, 1) := pR_mem c (col E1)
      have mf2 : pickC (0, r - 1) (1, r - 1) (col E2) = (0, r - 1) ∨
          pickC (0, r - 1) (1, r - 1) (col E2) = (1, r - 1) := pT_mem r (col E2)
      refine bind_isSome (cGo_some ⟨?_, ?_, (false, false), (true, false), by decide, ?_, ?_⟩) ?_
      · simp only [ShapeOK]; omega
      · refine ⟨fun hh => by simp only at hh; omega, fun _ => ?_⟩
        have hne' : col (c, (pickC (c - 1, 0) (c - 1, 1) (col E1)).2) ≠
            col (pickC (c - 1, 0) (c - 1, 1) (col E1)) := by
          rcases mf1 with h | h <;> rw [h] <;> simp only [col] <;> omega
        rwa [cf1] at hne'
      · rcases mf1 with h | h <;> rw [h] <;> simp only [NearC, Box.mem, cond] <;> omega
      · rcases hE1 with h | h <;> rw [h] <;> simp only [NearC, Box.mem, cond] <;> omega
      · intro PR _
        refine bind_isSome (cGo_some ⟨?_, ?_, (false, true), (false, false), by decide, ?_, ?_⟩) ?_
        · simp only [ShapeOK]; omega
        · refine ⟨fun hh => by simp only at hh; omega, fun _ => ?_⟩
          have hne' : col (pickC (0, r - 1) (1, r - 1) (col E2)) ≠
              col ((pickC (0, r - 1) (1, r - 1) (col E2)).1, r) := by
            rcases mf2 with h | h <;> rw [h] <;> simp only [col] <;> omega
          rwa [cf2] at hne'
        · rcases hE2 with h | h <;> rw [h] <;> simp only [NearC, Box.mem, cond] <;> omega
        · rcases mf2 with h | h <;> rw [h] <;> simp only [NearC, Box.mem, cond] <;> omega
        · intro PT _
          refine map_isSome (hgoZ _ _ _ _ _ _ ⟨gc, ?_, ?_, ?_⟩ (by omega))
          · show _ = pR c _; rw [cf1]; rfl
          · show _ = pT r _; rw [cf2]; rfl
          · rw [cf1, cf2]; exact LA.fits_col hf cf1 cf2
    | vpeel c =>
      simp only [laRun] at hf
      simp only [zValid, ShapeOK, evenB_iff] at hv
      simp only at gc
      unfold zRun
      have cf1 : col (pickC (c - 1, 0) (c - 1, 1) (col E1)) = col E1 := col_pR (col_lt _)
      have mf1 : pickC (c - 1, 0) (c - 1, 1) (col E1) = (c - 1, 0) ∨
          pickC (c - 1, 0) (c - 1, 1) (col E1) = (c - 1, 1) := pR_mem c (col E1)
      refine bind_isSome (cGo_some ⟨?_, ?_, (false, false), (true, false), by decide, ?_, ?_⟩) ?_
      · simp only [ShapeOK]; omega
      · refine ⟨fun hh => by simp only at hh; omega, fun _ => ?_⟩
        have hne' : col (c, (pickC (c - 1, 0) (c - 1, 1) (col E1)).2) ≠
            col (pickC (c - 1, 0) (c - 1, 1) (col E1)) := by
          rcases mf1 with h | h <;> rw [h] <;> simp only [col] <;> omega
        rwa [cf1] at hne'
      · rcases mf1 with h | h <;> rw [h] <;> simp only [NearC, Box.mem, cond] <;> omega
      · rcases hE1 with h | h <;> rw [h] <;> simp only [NearC, Box.mem, cond] <;> omega
      · intro PR _
        refine map_isSome (hgoZ _ _ _ _ _ _ ⟨gc, ?_, h2, ?_⟩ (by omega))
        · show _ = pR c _; rw [cf1]; rfl
        · rw [cf1]; exact LA.fits_col hf cf1 rfl
    | hpeel r =>
      simp only [laRun] at hf
      simp only [zValid, zWide, ShapeOK, evenB_iff] at hv
      simp only at gc
      unfold zRun
      have cf2 : col (pickC (0, r - 1) (1, r - 1) (col E2)) = col E2 := col_pT (col_lt _)
      have mf2 : pickC (0, r - 1) (1, r - 1) (col E2) = (0, r - 1) ∨
          pickC (0, r - 1) (1, r - 1) (col E2) = (1, r - 1) := pT_mem r (col E2)
      refine bind_isSome (cGo_some ⟨?_, ?_, (false, true), (false, false), by decide, ?_, ?_⟩) ?_
      · simp only [ShapeOK]; omega
      · refine ⟨fun hh => by simp only at hh; omega, fun _ => ?_⟩
        have hne' : col (pickC (0, r - 1) (1, r - 1) (col E2)) ≠
            col ((pickC (0, r - 1) (1, r - 1) (col E2)).1, r) := by
          rcases mf2 with h | h <;> rw [h] <;> simp only [col] <;> omega
        rwa [cf2] at hne'
      · rcases hE2 with h | h <;> rw [h] <;> simp only [NearC, Box.mem, cond] <;> omega
      · rcases mf2 with h | h <;> rw [h] <;> simp only [NearC, Box.mem, cond] <;> omega
      · intro PT _
        refine map_isSome (hgoZ _ _ _ _ _ _ ⟨gc, h1, ?_, ?_⟩ (by omega))
        · show _ = pT r _; rw [cf2]; rfl
        · rw [cf2]; exact LA.fits_col hf rfl cf2
end

end StGilbert
