/-
SPDX-License-Identifier: CC0-1.0
Dedicated to the public domain under CC0 1.0 Universal.
-/
import StGilbert.LongMain

/-!
# Narrow long boxes: tiled crinkly excursions and splices

Long boxes whose short side is 4 to 19. The parts of the box beyond the ends
are covered by a *tiled crinkly excursion* (`excTile`): recursively splicing
near-square `onePath` blocks (`U × h1` from `(0, 0)` to `(1, 0)`) at
alternating top corners (by horizontally mirroring each recursive level).
An excursion is spliced into the step between a corner cell of the block next
to it and the cell beside it (`spliceAt`): the upper excursion at the top-right
corner `(U - 1, y1 - 1) -- (U - 2, y1 - 1)` and the lower excursion at the
bottom-left corner `(0, y0) -- (1, y0)`.
-/

namespace StGilbert.Narrow

/-! ## Splices -/

/-- Insert `Q` into the step from `c` to `c'` (`Q` from the cell next to `c`
to the cell next to `c'`), or `Q` reversed into a step from `c'` to `c`. -/
def spliceAt (c c' : Cell) (Q : List Cell) : List Cell → List Cell
  | [] => []
  | [x] => [x]
  | x :: y :: rest =>
    if x = c ∧ y = c' then c :: (Q ++ c' :: rest)
    else if x = c' ∧ y = c then c' :: (Q.reverse ++ c :: rest)
    else x :: spliceAt c c' Q (y :: rest)

theorem spliceAt_pos {c c' : Cell} {Q : List Cell} (hcc : c ≠ c') :
    ∀ (A B : List Cell), c ∉ A → c' ∉ A → spliceAt c c' Q (A ++ c :: c' :: B) = A ++ c :: (Q ++ c' :: B)
  | [], B, _, _ => by simp [spliceAt]
  | x :: A, B, h1, h2 => by
    have hx1 : x ≠ c := fun e => h1 (by simp [e])
    have hx2 : x ≠ c' := fun e => h2 (by simp [e])
    have ih := spliceAt_pos (Q := Q) hcc A B (fun h => h1 (List.mem_cons_of_mem _ h))
      (fun h => h2 (List.mem_cons_of_mem _ h))
    cases A with
    | nil => simp [spliceAt, hx1, hx2]
    | cons y A' =>
      simp only [List.cons_append] at ih ⊢
      simp only [spliceAt, hx1, hx2, false_and, ↓reduceIte, ih]

theorem spliceAt_neg {c c' : Cell} {Q : List Cell} (hcc : c ≠ c') :
    ∀ (A B : List Cell), c ∉ A → c' ∉ A →
      spliceAt c c' Q (A ++ c' :: c :: B) = A ++ c' :: (Q.reverse ++ c :: B)
  | [], B, _, _ => by simp [spliceAt, Ne.symm hcc]
  | x :: A, B, h1, h2 => by
    have hx1 : x ≠ c := fun e => h1 (by simp [e])
    have hx2 : x ≠ c' := fun e => h2 (by simp [e])
    have ih := spliceAt_neg (Q := Q) hcc A B (fun h => h1 (List.mem_cons_of_mem _ h))
      (fun h => h2 (List.mem_cons_of_mem _ h))
    cases A with
    | nil => simp [spliceAt, hx1, hx2, hcc, Ne.symm hcc]
    | cons y A' =>
      simp only [List.cons_append] at ih ⊢
      simp only [spliceAt, hx1, hx2, false_and, ↓reduceIte, ih]

/-- The two pieces of a path around a step. -/
theorem path_split {A B : List Cell} {x y s t : Cell} (h : IsPathFT (A ++ x :: y :: B) s t) :
    IsPathFT (A ++ [x]) s x ∧ IsPathFT (y :: B) y t := by
  obtain ⟨hh, hl, hc⟩ := h
  refine ⟨⟨?_, by simp, ?_⟩, ⟨rfl, ?_, ?_⟩⟩
  · rw [← hh]; cases A <;> simp
  · exact hc.infix ⟨[], y :: B, by simp⟩
  · rw [← hl, show A ++ x :: y :: B = (A ++ [x]) ++ (y :: B) by simp,
      List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
  · exact hc.infix ⟨A ++ [x], [], by simp⟩

/-- **Splice**: an excursion `Q` over `R` from the cell next to the corner `c`
to the cell next to `c'` goes into the step between `c` and `c'` of a
Hamiltonian path of `B` that does not end at `c`; `c` has no neighbours in
`B` but `c'` and one more cell. -/
theorem splice_cover {B R Big : Box} {s t c c' d r r' : Cell} {P Q : List Cell}
    (hP : Cover B [(s, t)] [P]) (hQ : Cover R [(r, r')] [Q]) (hcs : c ≠ s) (hct : c ≠ t)
    (hcB : B.mem c) (hcc : c ≠ c') (hnb : ∀ p, B.mem p → Adj c p → p = c' ∨ p = d)
    (hr : Adj c r) (hr' : Adj r' c')
    (hpart : ∀ p, Big.mem p ↔ B.mem p ∨ R.mem p) (hdisj : ∀ p, B.mem p → ¬ R.mem p) :
    Cover Big [(s, t)] [spliceAt c c' Q P] ∧
      ∃ A B', (P = A ++ c :: c' :: B' ∧ spliceAt c c' Q P = A ++ c :: (Q ++ c' :: B')) ∨
        (P = A ++ c' :: c :: B' ∧ spliceAt c c' Q P = A ++ c' :: (Q.reverse ++ c :: B')) := by
  have hpath := hP.path
  have hnd : P.Nodup := by simpa using hP.2.1
  have hmem : ∀ p, p ∈ P ↔ B.mem p := by simpa using hP.2.2
  have hcP : c ∈ P := (hmem c).2 hcB
  have notin : ∀ {A L : List Cell} {a : Cell}, P = A ++ L → a ∈ L → a ∉ A := by
    intro A L a hAL haL haA
    rw [hAL] at hnd
    exact (List.nodup_append.1 hnd).2.2 a haA a haL rfl
  have key : ∃ A B', (P = A ++ c :: c' :: B' ∨ P = A ++ c' :: c :: B') ∧ c ∉ A ∧ c' ∉ A := by
    obtain ⟨A, B1, hAB⟩ := List.append_of_mem hcP
    have hA : A ≠ [] := by
      rintro rfl
      have := hpath.1; rw [hAB] at this; simp at this; exact hcs this
    have hB1 : B1 ≠ [] := by
      rintro rfl
      have := hpath.2.1; rw [hAB] at this; simp at this; exact hct this
    obtain ⟨A0, pd, rfl⟩ : ∃ A0 pd, A = A0 ++ [pd] :=
      ⟨A.dropLast, A.getLast hA, (List.dropLast_append_getLast hA).symm⟩
    obtain ⟨sc, B2, rfl⟩ : ∃ sc B2, B1 = sc :: B2 := by
      cases B1 with
      | nil => exact absurd rfl hB1
      | cons sc B2 => exact ⟨sc, B2, rfl⟩
    have hch := hpath.2.2
    rw [hAB] at hch
    have h3 : [pd, c, sc].IsChain Adj := hch.infix ⟨A0, B2, by simp⟩
    simp only [List.isChain_cons_cons, List.isChain_singleton, and_true] at h3
    obtain ⟨hpdc, hcsc⟩ := h3
    have hpdB : B.mem pd := (hmem pd).1 (by rw [hAB]; simp)
    have hscB : B.mem sc := (hmem sc).1 (by rw [hAB]; simp)
    have hne : pd ≠ sc := by
      intro e
      exact notin (A := A0 ++ [pd]) (L := c :: sc :: B2) (a := sc) hAB (by simp) (by simp [e])
    rcases hnb sc hscB hcsc with hs1 | hs1
    · rw [hs1] at hAB
      exact ⟨A0 ++ [pd], B2, Or.inl hAB, notin hAB (by simp), notin hAB (by simp)⟩
    · rcases hnb pd hpdB hpdc.symm with hp1 | hp1
      · rw [hp1] at hAB
        have hAB' : P = A0 ++ c' :: c :: sc :: B2 := by rw [hAB]; simp
        exact ⟨A0, sc :: B2, Or.inr hAB', notin hAB' (by simp), notin hAB' (by simp)⟩
      · exact absurd (hp1.trans hs1.symm) hne
  obtain ⟨A, B', hP', hcA, hc'A⟩ := key
  rcases hP' with hP' | hP'
  · have hs := spliceAt_pos (Q := Q) hcc A B' hcA hc'A
    rw [← hP'] at hs
    refine ⟨?_, A, B', Or.inl ⟨hP', hs⟩⟩
    rw [hs]
    obtain ⟨p1, p2⟩ := path_split (hP' ▸ hpath)
    have hpQ := hQ.path
    refine Cover.glue hP hQ hpart hdisj ?_ ?_
    · simp only [List.flatten_cons, List.flatten_nil, List.append_nil, hP', List.append_assoc,
        List.cons_append]
      exact List.Perm.append_left A (List.Perm.cons c List.perm_append_comm)
    · refine List.Forall₂.cons ?_ List.Forall₂.nil
      have := IsPathFT.append (IsPathFT.append p1 hpQ hr) p2 hr'
      simpa [List.append_assoc] using this
  · have hs := spliceAt_neg (Q := Q) hcc A B' hcA hc'A
    rw [← hP'] at hs
    refine ⟨?_, A, B', Or.inr ⟨hP', hs⟩⟩
    rw [hs]
    obtain ⟨p1, p2⟩ := path_split (hP' ▸ hpath)
    have hpQ := hQ.reverse.path
    refine Cover.glue hP hQ hpart hdisj ?_ ?_
    · simp only [List.flatten_cons, List.flatten_nil, List.append_nil, hP', List.append_assoc,
        List.cons_append]
      exact List.Perm.append_left A (List.Perm.cons c' (List.perm_append_comm.trans
        (List.Perm.append_left _ (List.reverse_perm Q))))
    · refine List.Forall₂.cons ?_ List.Forall₂.nil
      have := IsPathFT.append (IsPathFT.append p1 hpQ hr'.symm) p2 hr.symm
      simpa [List.append_assoc] using this

/-! ## Tiled crinkly excursions -/

/-- Minimum even excursion height `H ≥ 4` satisfying `U ≤ 3 * H`. -/
def minExcH (U : ℕ) : ℕ :=
  let m := max 4 ((U + 2) / 3)
  m + m % 2

/-- Maximum height solved as a single near-square `onePath` tile. -/
def singleMax (U : ℕ) : ℕ := min (3 * U) (max (2 * minExcH U) (U + U / 2))

/-- Crinkly tiled excursion over `U × H` (`4 ≤ U`, `H` even, `minExcH U ≤ H`)
from `(0, 0)` to `(1, 0)`, built by recursively splicing near-square `onePath`
tiles at alternating top corners via horizontal reflection. -/
def excTileGo : ℕ → ℕ → ℕ → List Cell
  | 0, _, _ => []
  | fuel + 1, U, H =>
    if H ≤ singleMax U then
      (onePath (boxO U H) (0, 0) (1, 0)).getD []
    else
      let h0 := U + U % 2
      let h1 := if H - h0 < minExcH U then H / 2 - (H / 2) % 2 else h0
      let Pbot := (onePath (boxO U h1) (0, 0) (1, 0)).getD []
      let Ptop := (excTileGo fuel U (H - h1)).map (fto ⟨0, h1, U, H - h1⟩ (true, false) false)
      spliceAt (U - 1, h1 - 1) (U - 2, h1 - 1) Ptop Pbot

/-- Tiled crinkly excursion over `U × H` from `(0, 0)` to `(1, 0)`. -/
def excTile (U H : ℕ) : List Cell := excTileGo H U H

theorem minExcH_facts (U : ℕ) :
    4 ≤ minExcH U ∧ minExcH U % 2 = 0 ∧ U ≤ 3 * minExcH U ∧
      (U ≤ 19 → minExcH U ≤ 8) ∧ (4 ≤ U → 2 * minExcH U ≤ 3 * U) ∧
      (4 ≤ U → minExcH U ≤ U + U % 2) := by
  unfold minExcH; dsimp only; omega

theorem exc_invS {U H : ℕ} (hU : 4 ≤ U) (hH : 4 ≤ H) (hUH : U ≤ 3 * H) (hHU : H ≤ 3 * U)
    (hev : H % 2 = 0) : InvS (boxO U H) (0, 0) (1, 0) := by
  refine ⟨⟨hU, hH, hUH, hHU⟩,
    ⟨Nat.zero_le _, by simp [boxO]; omega, Nat.zero_le _, by simp [boxO]; omega⟩,
    by decide,
    ⟨fun h => by simp [boxO] at h; omega, fun _ => by simp [col]⟩,
    (false, false), ⟨⟨Nat.zero_le _, by simp [boxO]; omega, Nat.zero_le _, by simp [boxO]; omega⟩,
      by simp [boxO]⟩⟩

theorem nb_corner_topR {y0 h U : ℕ} (hU : 2 ≤ U) (hh : 2 ≤ h) :
    ∀ p, (⟨0, y0, U, h⟩ : Box).mem p → Adj (U - 1, y0 + h - 1) p →
      p = (U - 2, y0 + h - 1) ∨ p = (U - 1, y0 + h - 2) := by
  intro p hp ha
  obtain ⟨px, py⟩ := p
  simp only [Box.mem] at hp
  unfold Adj at ha
  simp only at ha
  simp only [Prod.mk.injEq]
  omega

theorem nb_corner_bot {y0 h U : ℕ} :
    ∀ p, (⟨0, y0, U, h⟩ : Box).mem p → Adj (0, y0) p → p = (1, y0) ∨ p = (0, y0 + 1) := by
  intro p hp ha
  obtain ⟨px, py⟩ := p
  simp only [Box.mem] at hp
  unfold Adj at ha
  simp only at ha
  simp only [Prod.mk.injEq]
  omega

theorem excTileGo_cover : ∀ (fuel U H : ℕ), 4 ≤ U → H % 2 = 0 → minExcH U ≤ H → H ≤ fuel →
    Cover (boxO U H) [((0, 0), (1, 0))] [excTileGo fuel U H]
  | 0, U, H, _, _, hm, hf => by have := (minExcH_facts U).1; omega
  | fuel + 1, U, H, hU, hev, hm, hf => by
    obtain ⟨m4, mev, m3, -, m23, mho⟩ := minExcH_facts U
    unfold excTileGo
    split_ifs with hsm
    · have hHU : H ≤ 3 * U := by unfold singleMax at hsm; omega
      obtain ⟨P, hP, hcov⟩ := onePath_spec (exc_invS hU (by omega) (by omega) hHU hev)
      rw [hP]; exact hcov
    · dsimp only
      have h2m : 2 * minExcH U < H := by unfold singleMax at hsm; omega
      generalize hh1 : (if H - (U + U % 2) < minExcH U then H / 2 - (H / 2) % 2 else U + U % 2) = h1
      have h1f : minExcH U ≤ h1 ∧ h1 % 2 = 0 ∧ h1 ≤ 3 * U ∧
          minExcH U ≤ H - h1 ∧ (H - h1) % 2 = 0 ∧ H - h1 ≤ fuel := by
        rw [← hh1]; split_ifs <;> omega
      obtain ⟨Pbot, hPbot, cBot⟩ := onePath_spec (exc_invS hU (by omega) (by omega) h1f.2.2.1 h1f.2.1)
      rw [hPbot, Option.getD_some]
      have cTop0 := excTileGo_cover fuel U (H - h1) hU h1f.2.2.2.2.1 h1f.2.2.2.1 h1f.2.2.2.2.2
      have cTop : Cover ⟨0, h1, U, H - h1⟩ [((U - 1, h1), (U - 2, h1))]
          [(excTileGo fuel U (H - h1)).map (fto ⟨0, h1, U, H - h1⟩ (true, false) false)] := by
        have cf := Cover.frame (B := ⟨0, h1, U, H - h1⟩) (true, false) false
          (by simpa [fU, fV, boxO] using cTop0)
        simpa [fto] using cf
      have hnb := nb_corner_topR (y0 := 0) (U := U) (h := h1) (by omega) (by omega)
      simp only [Nat.zero_add] at hnb
      refine (splice_cover (Big := boxO U H) cBot cTop
        (by intro e; rw [Prod.ext_iff] at e; simp only at e; omega)
        (by intro e; rw [Prod.ext_iff] at e; simp only at e; omega)
        (by simp only [boxO, Box.mem]; omega)
        (by intro e; rw [Prod.ext_iff] at e; simp only at e; omega)
        hnb (by unfold Adj; omega) (by unfold Adj; omega)
        (fun p => by simp only [boxO, Box.mem]; omega)
        (fun p => by simp only [boxO, Box.mem]; omega)).1

theorem excTile_cover {U H : ℕ} (hU : 4 ≤ U) (hev : H % 2 = 0) (hm : minExcH U ≤ H) :
    Cover (boxO U H) [((0, 0), (1, 0))] [excTile U H] :=
  excTileGo_cover H U H hU hev hm le_rfl

/-! ## The narrow path in its frame -/

/-- Lowest row of the block of the ends: 4 rows below `s` made even, or 0
when fewer than `minExcH U` rows would be left below. -/
def ny0 (U : ℕ) (s : Cell) : ℕ :=
  if minExcH U + 4 ≤ s.2 then s.2 - 4 - (s.2 - 4) % 2 else 0

/-- Row above the block of the ends: 5 rows above `t`, the rest above even,
or the top when fewer than `minExcH U` rows would be left above. -/
def ny1 (U V : ℕ) (t : Cell) : ℕ :=
  if t.2 + 5 + minExcH U ≤ V then t.2 + 5 + (V - t.2 - 5) % 2 else V

/-- Far ends: top of the block of `s`, bottom of the block of `t`, the exit
of the first block and the end of the corner job between them. -/
def na (U : ℕ) (s : Cell) : ℕ := s.2 + 4 + (s.2 + 4 - ny0 U s) % 2
def nb (U : ℕ) (s t : Cell) : ℕ := t.2 - 3 - (t.2 - 3 - na U s) % 2
def nE (U : ℕ) (s : Cell) : Cell := pickC (0, na U s - 1) (1, na U s - 1) (1 - col s)
def nF (U : ℕ) (s t : Cell) : Cell :=
  pickC (U - 1, nb U s t - 1) (U - 2, nb U s t - 1) (1 - col ((nE U s).1, na U s))

theorem ny_facts (U V : ℕ) (s t : Cell) :
    ny0 U s % 2 = 0 ∧ ny0 U s ≤ s.2 ∧ (0 < ny0 U s → minExcH U ≤ ny0 U s ∧ ny0 U s + 4 ≤ s.2 ∧ s.2 ≤ ny0 U s + 5) ∧
    (ny0 U s = 0 → s.2 ≤ minExcH U + 3) ∧
    (V - ny1 U V t) % 2 = 0 ∧ (t.2 < V → t.2 < ny1 U V t) ∧ ny1 U V t ≤ V ∧
    (ny1 U V t < V → minExcH U ≤ V - ny1 U V t ∧ t.2 + 5 ≤ ny1 U V t ∧ ny1 U V t ≤ t.2 + 6) ∧
    (ny1 U V t = V → V ≤ t.2 + 4 + minExcH U) := by
  obtain ⟨m4, mev, -, -, -, -⟩ := minExcH_facts U
  unfold ny0 ny1; split_ifs <;> omega

/-- The block (or the two end blocks and the corner job between them). -/
def nCore (U V : ℕ) (s t : Cell) : List Cell :=
  if t.2 - s.2 ≤ 12 then stgPath ⟨0, ny0 U s, U, ny1 U V t - ny0 U s⟩ s t
  else stgPath ⟨0, ny0 U s, U, na U s - ny0 U s⟩ s (nE U s) ++
    (Long.lcGo (U + V + 1) ⟨0, na U s, U, nb U s t - na U s⟩ ((nE U s).1, na U s) (nF U s t)).getD [] ++
    stgPath ⟨0, nb U s t, U, ny1 U V t - nb U s t⟩ ((nF U s t).1, nb U s t) t

/-- The crinkly excursion above the block, rows `[y1, V)`, spliced at top-right. -/
def excHigh (U V y1 : ℕ) : List Cell :=
  (excTile U (V - y1)).map (fto ⟨0, y1, U, V - y1⟩ (true, false) false)

/-- The crinkly excursion below the block, rows `[0, y0)`, spliced at bottom-left. -/
def excLow (U y0 : ℕ) : List Cell :=
  (excTile U y0).map (fto (boxO U y0) (false, true) false)

/-- **The narrow path** in the frame `U × V` (ends with `s.2 ≤ t.2`): the
block of the ends with crinkly tiled excursions spliced at its top-right and
bottom-left corners. -/
def nCan (U V : ℕ) (s t : Cell) : List Cell :=
  let P1 := if ny1 U V t < V then
      spliceAt (U - 1, ny1 U V t - 1) (U - 2, ny1 U V t - 1) (excHigh U V (ny1 U V t)) (nCore U V s t)
    else nCore U V s t
  if 0 < ny0 U s then spliceAt (0, ny0 U s) (1, ny0 U s) (excLow U (ny0 U s)) P1 else P1

theorem excHigh_cover {U V y1 : ℕ} (hU : 4 ≤ U) (hev : (V - y1) % 2 = 0) (hm : minExcH U ≤ V - y1) :
    Cover ⟨0, y1, U, V - y1⟩ [((U - 1, y1), (U - 2, y1))] [excHigh U V y1] := by
  have c := Cover.frame (B := ⟨0, y1, U, V - y1⟩) (true, false) false
    (by simpa [fU, fV, boxO] using excTile_cover hU hev hm)
  simpa [excHigh, fto] using c

theorem excLow_cover {U y0 : ℕ} (hU : 4 ≤ U) (hev : y0 % 2 = 0) (hm : minExcH U ≤ y0) :
    Cover ⟨0, 0, U, y0⟩ [((0, y0 - 1), (1, y0 - 1))] [excLow U y0] := by
  have c := Cover.frame (B := boxO U y0) (false, true) false
    (by simpa [fU, fV, boxO] using excTile_cover hU hev hm)
  simpa [excLow, fto, boxO] using c

/-! ## The narrow path visits every cell -/

theorem pickC_cases (a b : Cell) (k : ℕ) : pickC a b k = a ∨ pickC a b k = b := by
  unfold pickC; split_ifs <;> simp

theorem na_facts (U : ℕ) (s : Cell) : (na U s - ny0 U s) % 2 = 0 ∧ s.2 + 4 ≤ na U s ∧ na U s ≤ s.2 + 5 := by
  have := (ny_facts U 0 s s).2.1
  unfold na; omega

theorem nb_facts (U : ℕ) (s t : Cell) : (nb U s t - na U s) % 2 = 0 ∨ t.2 < na U s + 3 := by
  unfold nb; omega

theorem nE_facts (U : ℕ) (s : Cell) :
    (nE U s).2 = na U s - 1 ∧ (nE U s).1 ≤ 1 ∧ ((nE U s).1 + (nE U s).2) % 2 = 1 - (s.1 + s.2) % 2 := by
  have hc : col (nE U s) = 1 - col s := col_pickC (by simp only [col]; omega) (by have := col_lt s; omega)
  unfold col at hc
  refine ⟨?_, ?_, hc⟩
  · unfold nE; rcases pickC_cases (0, na U s - 1) (1, na U s - 1) (1 - col s) with h | h <;> rw [h]
  · unfold nE; rcases pickC_cases (0, na U s - 1) (1, na U s - 1) (1 - col s) with h | h <;> simp [h]

theorem nF_facts (U : ℕ) (s t : Cell) (hU : 2 ≤ U) (h1 : 1 ≤ nb U s t) :
    (nF U s t).2 = nb U s t - 1 ∧ U ≤ (nF U s t).1 + 2 ∧ (nF U s t).1 < U ∧
      ((nF U s t).1 + (nF U s t).2) % 2 = 1 - ((nE U s).1 + na U s) % 2 := by
  have hc : col (nF U s t) = 1 - col ((nE U s).1, na U s) :=
    col_pickC (by simp only [col]; omega) (by have := col_lt ((nE U s).1, na U s); omega)
  unfold col at hc
  refine ⟨?_, ?_, ?_, hc⟩
  · unfold nF
    rcases pickC_cases (U - 1, nb U s t - 1) (U - 2, nb U s t - 1) (1 - col ((nE U s).1, na U s)) with h | h <;> rw [h]
  · unfold nF
    rcases pickC_cases (U - 1, nb U s t - 1) (U - 2, nb U s t - 1) (1 - col ((nE U s).1, na U s)) with h | h <;>
      rw [h] <;> dsimp only <;> omega
  · unfold nF
    rcases pickC_cases (U - 1, nb U s t - 1) (U - 2, nb U s t - 1) (1 - col ((nE U s).1, na U s)) with h | h <;>
      rw [h] <;> dsimp only <;> omega

/-- Run bound target of `nCore` depending on which excursions are present. -/
def coreBound (U V : ℕ) (s t : Cell) : ℕ :=
  if 0 < ny0 U s ∧ ny1 U V t < V then 24
  else if 0 < ny0 U s ∨ ny1 U V t < V then 28
  else 34

/-- Run bounds of two small end blocks with a long corner job between them. -/
theorem rbp_three {B1 B3 : Box} {a1 b1 a3 b3 : Cell} {P1 PM P3 : List Cell}
    (c1 : Cover B1 [(a1, b1)] [P1]) (c3 : Cover B3 [(a3, b3)] [P3]) (hM : RunInv PM) (nM : PM ≠ [])
    (hw1 : B1.w ≤ 19) (hh1 : B1.h ≤ 19) (hw3 : B3.w ≤ 19) (hh3 : B3.h ≤ 19) :
    RBP 24 24 24 24 (P1 ++ PM ++ P3) := by
  obtain ⟨n1, ch1, m1⟩ := cover1_facts c1
  obtain ⟨n3, ch3, m3⟩ := cover1_facts c3
  have r1 := rbp_box (m := 18) ch1 m1 (by omega) (by omega)
  have r3 := rbp_box (m := 18) ch3 m3 (by omega) (by omega)
  have a1 := rbp_xc r1 hM n1 nM
  have a2 := rbp_xx a1 r3 (append_ne_nil n1) n3
  exact a2.mono (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 2000000 in
theorem nCore_facts {U V : ℕ} {s t : Cell} (hU : 4 ≤ U) (hV : 10 ≤ V) (hs : (boxO U V).mem s)
    (ht : (boxO U V).mem t) (hst : s ≠ t) (hc : Compat (boxO U V) s t) (hle : s.2 ≤ t.2) :
    Cover ⟨0, ny0 U s, U, ny1 U V t - ny0 U s⟩ [(s, t)] [nCore U V s t] ∧
      (U ≤ 19 → RBP (coreBound U V s t) (coreBound U V s t) (coreBound U V s t) (coreBound U V s t)
        (nCore U V s t)) := by
  obtain ⟨f1, f2, f3, f3z, f4, f5, f6, f7, f7z⟩ := ny_facts U V s t
  have hm8 : U ≤ 19 → minExcH U ≤ 8 := (minExcH_facts U).2.2.2.1
  have hs' := hs
  have ht' := ht
  simp only [boxO, Box.mem] at hs' ht'
  have f5' := f5 (by omega)
  obtain ⟨hc1, hc2⟩ := hc
  simp only [boxO, col] at hc1 hc2
  unfold nCore
  split_ifs with hcl
  · have h4h : 4 ≤ ny1 U V t - ny0 U s := by
      by_cases h0 : 0 < ny0 U s <;> by_cases h1 : ny1 U V t < V
      · have := f3 h0; have := f7 h1; omega
      · have := f3 h0; omega
      · have := f7 h1; omega
      · omega
    have c := stgPath_spec (B := ⟨0, ny0 U s, U, ny1 U V t - ny0 U s⟩) (s := s) (t := t) (by dsimp only; omega)
      (by dsimp only; omega) (by simp only [Box.mem]; omega)
      (by simp only [Box.mem]; omega) hst ⟨fun h => by dsimp only at h ⊢; simp only [col]; omega,
        fun h => by dsimp only at h ⊢; simp only [col]; omega⟩
    refine ⟨c, fun hU19 => ?_⟩
    obtain ⟨-, hch, hm⟩ := cover1_facts c
    have hm8' := hm8 hU19
    unfold coreBound
    split_ifs with hboth hone
    · have := f3 hboth.1; have := f7 hboth.2
      exact (rbp_box (m := 22) hch hm (by dsimp only; omega) (by dsimp only; omega)).mono
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · have hle29 : ny1 U V t - ny0 U s ≤ 29 := by
        rcases hone with h0 | h1
        · have := f3 h0; have h1e : ny1 U V t = V := by omega
          have := f7z h1e; omega
        · have := f7 h1; have h0e : ny0 U s = 0 := by omega
          have := f3z h0e; omega
      exact rbp_box (m := 28) hch hm (by dsimp only; omega) (by dsimp only; omega)
    · have h0e : ny0 U s = 0 := by omega
      have h1e : ny1 U V t = V := by omega
      have := f3z h0e; have := f7z h1e
      exact rbp_box (m := 34) hch hm (by dsimp only; omega) (by dsimp only; omega)
  · obtain ⟨g1, g2, g3⟩ := na_facts U s
    have g4 := (nb_facts U s t).resolve_right (by omega)
    have g5 : t.2 - 4 ≤ nb U s t ∧ nb U s t ≤ t.2 - 3 := by unfold nb; omega
    obtain ⟨e1, e2, e3⟩ := nE_facts U s
    obtain ⟨k1, k2, k3, k4⟩ := nF_facts U s t (by omega) (by omega)
    generalize nE U s = e at e1 e2 e3 k4 ⊢
    generalize nF U s t = f at k1 k2 k3 k4 ⊢
    have hs1 : U ≤ 19 → na U s - ny0 U s ≤ 19 := by
      intro hU19; have := hm8 hU19
      by_cases h0 : 0 < ny0 U s
      · have := f3 h0; omega
      · have := f3z (by omega); omega
    have hs3 : U ≤ 19 → ny1 U V t - nb U s t ≤ 19 := by
      intro hU19; have := hm8 hU19
      by_cases h1 : ny1 U V t < V
      · have := f7 h1; omega
      · have := f7z (by omega); omega
    have hcb : 24 ≤ coreBound U V s t := by unfold coreBound; split_ifs <;> omega
    generalize coreBound U V s t = cb at hcb ⊢
    generalize ny0 U s = y0 at f1 f2 f3 f3z g1 g2 g3 hs1 ⊢
    generalize ny1 U V t = y1 at f4 f5' f6 f7 f7z hs3 ⊢
    generalize na U s = a at g1 g2 g3 g4 g5 e1 e3 k4 hs1 ⊢
    generalize nb U s t = b at g4 g5 k1 k4 hs3 ⊢
    clear f3 f3z f7 f7z hm8
    obtain ⟨ex, ey⟩ := e
    obtain ⟨fx, fy⟩ := f
    simp only at e1 e2 e3 k1 k2 k3 k4 ⊢
    subst e1 k1
    have cS := stgPath_spec (B := ⟨0, y0, U, a - y0⟩) (s := s) (t := (ex, a - 1)) (by dsimp only; omega)
      (by dsimp only; omega) (by simp only [Box.mem]; omega) (by simp only [Box.mem]; omega)
      (by intro h; rw [Prod.ext_iff] at h; simp only at h; omega)
      ⟨fun h => by dsimp only at h; omega, fun _ => by simp only [col]; omega⟩
    have hinv : Long.InvLC ⟨0, a, U, b - a⟩ (ex, a) (fx, b - 1) := by
      refine ⟨hU, by dsimp only; omega, ⟨fun h => by dsimp only at h; omega,
        fun _ => by simp only [col]; omega⟩, (false, false), (true, true), by simp,
        ⟨by simp only [Box.mem]; omega, by simp only [cond]; omega⟩,
        ⟨by simp only [Box.mem]; omega, by simp only [cond]; omega⟩, ?_⟩
      by_cases hsq : U = b - a
      · exact Or.inl ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega,
          by dsimp only; omega⟩
      · refine Or.inr (Or.inr ?_)
        unfold Long.LongOpp
        dsimp only
        rcases Nat.lt_or_gt_of_ne hsq with h | h
        · exact Or.inl ⟨h, by decide⟩
        · exact Or.inr ⟨h, by decide⟩
    have hsome := Long.lcGo_complete (U + V + 1) _ _ _ (by dsimp only; omega) hinv
    obtain ⟨PM, hPM⟩ := Option.isSome_iff_exists.1 hsome
    rw [hPM, Option.getD_some]
    have cM := Long.lcGo_sound _ _ _ _ _ hPM
    have cT := stgPath_spec (B := ⟨0, b, U, y1 - b⟩) (s := (fx, b)) (t := t) (by dsimp only; omega)
      (by dsimp only; omega) (by simp only [Box.mem]; omega) (by simp only [Box.mem]; omega)
      (by intro h; rw [Prod.ext_iff] at h; simp only at h; omega)
      ⟨fun h => by dsimp only at h; simp only [col]; omega, fun h => by dsimp only at h; simp only [col]; omega⟩
    have g12 := glue2 (B := ⟨0, y0, U, b - y0⟩) cS cM (fun p => by simp only [Box.mem]; omega)
      (fun p => by simp only [Box.mem]; omega) (by unfold Adj; omega)
    refine ⟨glue2 (B := ⟨0, y0, U, y1 - y0⟩) g12 cT (fun p => by simp only [Box.mem]; omega)
      (fun p => by simp only [Box.mem]; omega) (by unfold Adj; omega), fun hU19 => ?_⟩
    exact (rbp_three cS cT (Long.lcGo_runs _ _ _ _ _ hPM) (cover1_facts cM).1 hU19 (hs1 hU19) hU19
      (hs3 hU19)).mono hcb hcb hcb hcb

theorem nCore_cover {U V : ℕ} {s t : Cell} (hU : 4 ≤ U) (hV : 10 ≤ V) (hs : (boxO U V).mem s)
    (ht : (boxO U V).mem t) (hst : s ≠ t) (hc : Compat (boxO U V) s t) (hle : s.2 ≤ t.2) :
    Cover ⟨0, ny0 U s, U, ny1 U V t - ny0 U s⟩ [(s, t)] [nCore U V s t] :=
  (nCore_facts hU hV hs ht hst hc hle).1

set_option maxHeartbeats 2000000 in
/-- **The narrow path is a Hamiltonian path** (frame `U × V`, `s.2 ≤ t.2`). -/
theorem nCan_cover {U V : ℕ} {s t : Cell} (hU : 4 ≤ U) (hV : 10 ≤ V) (hs : (boxO U V).mem s)
    (ht : (boxO U V).mem t) (hst : s ≠ t) (hc : Compat (boxO U V) s t) (hle : s.2 ≤ t.2) :
    Cover (boxO U V) [(s, t)] [nCan U V s t] := by
  obtain ⟨f1, f2, f3, -, f4, f5, f6, f7, -⟩ := ny_facts U V s t
  have hs' := hs
  have ht' := ht
  simp only [boxO, Box.mem] at hs' ht'
  have f5' := f5 (by omega)
  have core := nCore_cover hU hV hs ht hst hc hle
  have up : Cover ⟨0, ny0 U s, U, V - ny0 U s⟩ [(s, t)]
      [if ny1 U V t < V then
          spliceAt (U - 1, ny1 U V t - 1) (U - 2, ny1 U V t - 1) (excHigh U V (ny1 U V t)) (nCore U V s t)
        else nCore U V s t] := by
    by_cases h1 : ny1 U V t < V
    · simp only [h1, ↓reduceIte]
      obtain ⟨g1, g2, -⟩ := f7 h1
      have hh : 2 ≤ ny1 U V t - ny0 U s := by omega
      have hnb := nb_corner_topR (y0 := ny0 U s) (U := U) (by omega) hh
      rw [show ny0 U s + (ny1 U V t - ny0 U s) - 1 = ny1 U V t - 1 by omega,
        show ny0 U s + (ny1 U V t - ny0 U s) - 2 = ny1 U V t - 2 by omega] at hnb
      refine (splice_cover (Big := ⟨0, ny0 U s, U, V - ny0 U s⟩) core (excHigh_cover hU f4 g1)
        ?_ ?_ ?_ ?_ hnb ?_ ?_ ?_ ?_).1
      · intro h; rw [Prod.ext_iff] at h; simp only at h; omega
      · intro h; rw [Prod.ext_iff] at h; simp only at h; omega
      · simp only [Box.mem]; omega
      · intro h; rw [Prod.ext_iff] at h; simp only at h; omega
      · unfold Adj; omega
      · unfold Adj; omega
      · intro p; simp only [Box.mem]; omega
      · intro p; simp only [Box.mem]; omega
    · simp only [h1, ↓reduceIte]
      have e : ny1 U V t = V := by omega
      rw [e] at core
      exact core
  unfold nCan
  dsimp only
  by_cases h0 : 0 < ny0 U s
  · simp only [h0, ↓reduceIte]
    obtain ⟨g1, g2, -⟩ := f3 h0
    refine (splice_cover (Big := boxO U V) (d := (0, ny0 U s + 1)) up (excLow_cover hU f1 g1)
      ?_ ?_ ?_ ?_ nb_corner_bot ?_ ?_ ?_ ?_).1
    · intro h; rw [Prod.ext_iff] at h; simp only at h; omega
    · intro h; rw [Prod.ext_iff] at h; simp only at h; omega
    · simp only [Box.mem]; omega
    · intro h; rw [Prod.ext_iff] at h; simp at h
    · unfold Adj; omega
    · unfold Adj; omega
    · intro p; simp only [boxO, Box.mem]; omega
    · intro p; simp only [Box.mem]; omega
  · simp only [h0, ↓reduceIte]
    have e : ny0 U s = 0 := by omega
    rw [e] at up
    simpa [boxO] using up

/-- The narrow path on any box: the frame with the long side vertical, ends
ordered by row. -/
def narrowPath (B : Box) (s t : Cell) : List Cell :=
  let sw := Long.lsw B
  let s' := ffr B (false, false) sw s
  let t' := ffr B (false, false) sw t
  (if s'.2 ≤ t'.2 then nCan (fU B sw) (fV B sw) s' t'
    else (nCan (fU B sw) (fV B sw) t' s').reverse).map (fto B (false, false) sw)

theorem narrowPath_cover {B : Box} {s t : Cell} (hU : 4 ≤ min B.w B.h) (hV : 10 ≤ max B.w B.h)
    (hs : B.mem s) (ht : B.mem t) (hst : s ≠ t) (hc : Compat B s t) :
    Cover B [(s, t)] [narrowPath B s t] := by
  obtain ⟨eU, eV⟩ := Long.fU_lsw B
  have ms := ffr_mem (k := (false, false)) (sw := Long.lsw B) hs
  have mt := ffr_mem (k := (false, false)) (sw := Long.lsw B) ht
  have hne : ffr B (false, false) (Long.lsw B) s ≠ ffr B (false, false) (Long.lsw B) t := by
    intro e
    have := congrArg (fto B (false, false) (Long.lsw B)) e
    rw [fto_ffr hs, fto_ffr ht] at this
    exact hst this
  have hcf := Long.compat_ffr (false, false) (Long.lsw B) hs ht hc
  unfold narrowPath
  dsimp only
  split_ifs with hle
  · exact Long.frame_back hs ht (nCan_cover (by rw [eU]; exact hU) (by rw [eV]; exact hV) ms mt hne hcf hle)
  · have c := nCan_cover (by rw [eU]; exact hU) (by rw [eV]; exact hV) mt ms (Ne.symm hne)
      (compat_symm hcf) (by omega)
    exact Long.frame_back hs ht c.reverse

end StGilbert.Narrow
