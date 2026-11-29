/-
SPDX-License-Identifier: CC0-1.0
Dedicated to the public domain under CC0 1.0 Universal.
-/
import StGilbert.IPS

/-!
# A computable Itai–Papadimitriou–Szwarcfiter solver

`ipsPath w h s t` builds a Hamiltonian path of the `w × h` grid from `s` to
`t` for every acceptable problem (`GridHam.IsAcceptable`: colour compatible
and not one of the forbidden cases F1–F3, which occur only when a side is at
most 3), by the construction of IPS (1982) as proved in the package
`grid_ham` (`GridHam.suff_all`): transpose so that `h ≤ w`, swap the ends so
that `s.1 ≤ t.1`; on the small prime shapes look the path up
(`primeLookup`); otherwise strip the two left columns, strip the two right
columns, or split after column 1, and solve the smaller problems.

Stripping the two right columns needs a step of the smaller path along its
last column; `findColEdge` finds the first one, and `rightDetour` runs
through the two new columns between its cells. The lemmas below with
explicit paths are adapted from `grid_ham` (CC0), whose versions state only
that a path exists.

Main theorem: `ipsPath_valid`.
-/

namespace GridHam

/-- The first step of `p` between two cells of column `X`. -/
def findColEdge (X : ℕ) : List Coord → Option (List Coord × Coord × Coord × List Coord)
  | a :: b :: l2 =>
    if a.1 = X ∧ b.1 = X then some ([], a, b, l2)
    else (findColEdge X (b :: l2)).map (fun r => (a :: r.1, r.2.1, r.2.2.1, r.2.2.2))
  | _ => none

theorem findColEdge_spec (X : ℕ) : ∀ (p : List Coord) (r : List Coord × Coord × Coord × List Coord),
    findColEdge X p = some r → p = r.1 ++ r.2.1 :: r.2.2.1 :: r.2.2.2 ∧ r.2.1.1 = X ∧ r.2.2.1.1 = X
  | [], r, h => by simp [findColEdge] at h
  | [_], r, h => by simp [findColEdge] at h
  | a :: b :: l2, r, h => by
    unfold findColEdge at h
    split_ifs at h with hab
    · simp only [Option.some.injEq] at h
      subst h
      exact ⟨rfl, hab⟩
    · obtain ⟨r', hr', rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨e, h1, h2⟩ := findColEdge_spec X (b :: l2) r' hr'
      refine ⟨?_, h1, h2⟩
      rw [e]
      simp

theorem findColEdge_isSome (X : ℕ) : ∀ (l1 : List Coord) (a b : Coord) (l2 : List Coord),
    a.1 = X → b.1 = X → (findColEdge X (l1 ++ a :: b :: l2)).isSome
  | [], a, b, l2, ha, hb => by simp [findColEdge, ha, hb]
  | x :: l1, a, b, l2, ha, hb => by
    have ih := findColEdge_isSome X l1 a b l2 ha hb
    obtain ⟨y, rest, hyr⟩ : ∃ y rest, l1 ++ a :: b :: l2 = y :: rest := by
      cases l1 <;> simp
    rw [hyr] at ih
    rw [List.cons_append, hyr]
    unfold findColEdge
    split_ifs
    · rfl
    · simpa using ih

/-- Strip of the two right columns: the path of the grid two columns
narrower, with a detour through the two new columns at its first step along
its last column. -/
def stripRightP (w h : ℕ) (p : List Coord) : List Coord :=
  match findColEdge (w - 3) p with
  | none => p
  | some (l1, a, b, l2) =>
    if b.2 = a.2 + 1 then l1 ++ a :: (rightDetour (w - 2) h a.2 ++ b :: l2)
    else (l2.reverse ++ b :: (rightDetour (w - 2) h b.2 ++ a :: l1.reverse)).reverse

theorem validPath_splitV
    (width height cut cutRow : ℕ) (s t : Coord) (pL pR : List Coord)
    (hcutRange' : cut < t.1)
    (hleft : ValidPath (cut + 1) height s (cut, cutRow) pL)
    (hright : ValidPath (width - (cut + 1)) height (0, cutRow) (t.1 - (cut + 1), t.2) pR) :
    ValidPath width height s t (pL ++ pR.map (shiftX (cut + 1))) := by
  obtain ⟨lenL, headL, lastL, ndL, inL, covL, chL⟩ := hleft
  obtain ⟨lenR, headR, lastR, ndR, inR, covR, chR⟩ := hright
  cases pR with
  | nil => simp at headR
  | cons b restR =>
    have hb : b = (0, cutRow) := by simpa using headR
    have hbin := inR b (List.mem_cons.mpr (Or.inl rfl))
    unfold InBounds at hbin
    have hwide : cut + 1 < width := by omega
    have hle : cut + 1 ≤ width := by omega
    unfold ValidPath
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- length
      rw [List.length_append, List.length_map, lenL, lenR, ← Nat.add_mul,
        Nat.add_sub_of_le hle]
    · -- head
      cases pL with
      | nil => simp at headL
      | cons a restL => simpa using headL
    · -- last
      rw [show (b :: restR).map (shiftX (cut + 1)) =
          shiftX (cut + 1) b :: restR.map (shiftX (cut + 1)) from rfl,
        getLast?_append_cons,
        show shiftX (cut + 1) b :: restR.map (shiftX (cut + 1)) =
          (b :: restR).map (shiftX (cut + 1)) from rfl,
        getLast?_map_coord (shiftX (cut + 1)) (b :: restR) _ lastR]
      congr 1
      unfold shiftX
      ext
      · show t.1 - (cut + 1) + (cut + 1) = t.1
        omega
      · rfl
    · -- no repeats
      apply nodup_append_of pL _ ndL
      · apply nodup_map_coord (shiftX (cut + 1)) _ (b :: restR) ndR
        intro v w hvw
        unfold shiftX at hvw
        have h1 := congrArg Prod.fst hvw
        have h2 := congrArg Prod.snd hvw
        dsimp only at h1 h2
        ext
        · omega
        · omega
      · intro v hv w hw
        obtain ⟨u, _, rfl⟩ := List.mem_map.mp hw
        have hv' := inL v hv
        unfold InBounds at hv'
        intro heq
        have h1 := congrArg Prod.fst heq
        unfold shiftX at h1
        dsimp only at h1
        omega
    · -- every vertex in bounds
      intro v hv
      rcases List.mem_append.mp hv with h | h
      · have hv' := inL v h
        unfold InBounds at hv' ⊢
        exact ⟨by omega, hv'.2⟩
      · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h
        have hu' := inR u hu
        unfold InBounds at hu' ⊢
        unfold shiftX
        dsimp only
        exact ⟨by omega, hu'.2⟩
    · -- every grid vertex covered
      intro v hv
      obtain ⟨hvx, hvy⟩ := (mem_allCoords width height v).mp hv
      by_cases hc : v.1 ≤ cut
      · exact List.mem_append.mpr (Or.inl
          (covL v ((mem_allCoords (cut + 1) height v).mpr ⟨by omega, hvy⟩)))
      · have hu := covR (v.1 - (cut + 1), v.2)
          ((mem_allCoords (width - (cut + 1)) height _).mpr ⟨by dsimp only; omega, hvy⟩)
        refine List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨_, hu, ?_⟩))
        unfold shiftX
        ext
        · show v.1 - (cut + 1) + (cut + 1) = v.1
          omega
        · rfl
    · -- consecutive vertices adjacent
      have hadj : Adjacent (cut, cutRow) (shiftX (cut + 1) b) := by
        rw [hb]
        unfold Adjacent shiftX
        simp
      have hchR' : chainAdjacent ((b :: restR).map (shiftX (cut + 1))) = true :=
        chainAdjacent_map_shiftX (cut + 1) (b :: restR) chR
      exact chainAdjacent_append pL (shiftX (cut + 1) b) (restR.map (shiftX (cut + 1)))
        (cut, cutRow) lastL chL hadj hchR'

theorem validPath_transpose {width height : ℕ} {s t : Coord} {p : List Coord}
    (h : ValidPath width height s t p) :
    ValidPath height width (swapXY s) (swapXY t) (p.map swapXY) := by
  obtain ⟨hlen, hhead, hlast, hnd, hin, hcov, hch⟩ := h
  cases p with
  | nil => simp at hhead
  | cons a l =>
    have has : a = s := by simpa using hhead
    unfold ValidPath
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [List.length_map, hlen, Nat.mul_comm]
    · show (swapXY a :: l.map swapXY).head? = some (swapXY s)
      rw [has]
      rfl
    · exact getLast?_map_coord swapXY (a :: l) t hlast
    · apply nodup_map_coord swapXY _ (a :: l) hnd
      intro v w hvw
      unfold swapXY at hvw
      have h1 := congrArg Prod.fst hvw
      have h2 := congrArg Prod.snd hvw
      dsimp only at h1 h2
      ext
      · omega
      · omega
    · intro v hv
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
      have hu' := hin u hu
      unfold InBounds at hu' ⊢
      unfold swapXY
      dsimp only
      exact ⟨hu'.2, hu'.1⟩
    · intro v hv
      obtain ⟨hx, hy⟩ := (mem_allCoords height width v).mp hv
      have hu := hcov (swapXY v) ((mem_allCoords width height _).mpr
        ⟨by unfold swapXY; dsimp only; exact hy, by unfold swapXY; dsimp only; exact hx⟩)
      exact List.mem_map.mpr ⟨swapXY v, hu, rfl⟩
    · exact chainAdjacent_map swapXY (fun v w hvw => adjacent_swapXY hvw) (a :: l) hch

theorem validPath_reflect {width height : ℕ} {s t : Coord} {p : List Coord}
    (h : ValidPath width height s t p) :
    ValidPath width height (reflectX width s) (reflectX width t) (p.map (reflectX width)) := by
  obtain ⟨hlen, hhead, hlast, hnd, hin, hcov, hch⟩ := h
  cases p with
  | nil => simp at hhead
  | cons a l =>
    have has : a = s := by simpa using hhead
    unfold ValidPath
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [List.length_map, hlen]
    · show (reflectX width a :: l.map (reflectX width)).head? = some (reflectX width s)
      rw [has]
      rfl
    · exact getLast?_map_coord (reflectX width) (a :: l) t hlast
    · apply nodup_map_coord_on (reflectX width) (a :: l) _ hnd
      intro v hv u hu hvu
      have hv' := hin v hv
      have hu' := hin u hu
      unfold InBounds at hv' hu'
      unfold reflectX at hvu
      have h1 := congrArg Prod.fst hvu
      have h2 := congrArg Prod.snd hvu
      dsimp only at h1 h2
      ext
      · omega
      · omega
    · intro v hv
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
      have hu' := hin u hu
      unfold InBounds at hu' ⊢
      unfold reflectX
      dsimp only
      exact ⟨by omega, hu'.2⟩
    · intro v hv
      obtain ⟨hx, hy⟩ := (mem_allCoords width height v).mp hv
      have hu := hcov (reflectX width v) ((mem_allCoords width height _).mpr
        ⟨by unfold reflectX; dsimp only; omega, by unfold reflectX; dsimp only; exact hy⟩)
      refine List.mem_map.mpr ⟨reflectX width v, hu, ?_⟩
      unfold reflectX
      ext
      · show width - 1 - (width - 1 - v.1) = v.1
        omega
      · rfl
    · apply chainAdjacent_map_on (reflectX width) (a :: l) _ hch
      intro v hv u hu hadj
      have hv' := hin v hv
      have hu' := hin u hu
      unfold InBounds at hv' hu'
      unfold Adjacent at hadj ⊢
      unfold reflectX
      dsimp only
      omega

theorem validPath_stripRight (width height : ℕ) (s t : Coord) (p : List Coord)
    (hs : s.1 + 2 < width)
    (hfree : ∃ y, y < height ∧ (width - 3, y) ≠ s ∧ (width - 3, y) ≠ t)
    (hv : ValidPath (width - 2) height s t p) :
    ValidPath width height s t (stripRightP width height p) := by
  obtain ⟨y0, hy0, hys, hyt⟩ := hfree
  have hv0 := hv
  obtain ⟨hlen, hhead, hlast, hnd, hin, hcov, hch⟩ := hv0
  have hw1 : 1 ≤ width - 2 := by omega
  have hvmem : (width - 3, y0) ∈ p :=
    hcov _ ((mem_allCoords _ _ _).mpr ⟨by dsimp only; omega, hy0⟩)
  have hhd : p.head? ≠ some (width - 3, y0) := by
    intro h
    rw [hhead] at h
    exact hys (Option.some.inj h).symm
  have hlst : p.getLast? ≠ some (width - 3, y0) := by
    intro h
    rw [hlast] at h
    exact hyt (Option.some.inj h).symm
  have hbound : ∀ u ∈ p, u.1 ≤ width - 3 := by
    intro u hu
    have hu' := hin u hu
    unfold InBounds at hu'
    omega
  obtain ⟨l1', a', b', l2', hp', ha', hb'⟩ :=
    exists_col_edge (width - 3) p hch hnd hbound _ hvmem rfl hhd hlst
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 (findColEdge_isSome (width - 3) l1' a' b' l2' ha' hb')
  rw [← hp'] at hr
  obtain ⟨hp, ha, hb⟩ := findColEdge_spec (width - 3) p r hr
  obtain ⟨l1, a, b, l2⟩ := r
  simp only at hp ha hb
  unfold stripRightP
  rw [hr]
  dsimp only
  have hc2 : chainAdjacent (a :: b :: l2) = true :=
    chainAdjacent_suffix l1 _ (by rw [← hp]; exact hch)
  have hc' : (adjacentB a b && chainAdjacent (b :: l2)) = true := by
    simpa [chainAdjacent] using hc2
  simp at hc'
  obtain ⟨hab, _⟩ := hc'
  have hadj : Adjacent a b := by
    unfold adjacentB at hab
    by_contra hcon
    simp [hcon] at hab
  obtain ⟨ax, ay⟩ := a
  obtain ⟨bx, byy⟩ := b
  dsimp only at ha hb ⊢
  unfold Adjacent at hadj
  dsimp only at hadj
  have hax : ax = width - 2 - 1 := by omega
  have hbx : bx = width - 2 - 1 := by omega
  rw [hax, hbx] at hp
  have e : width - 2 + 2 = width := by omega
  rcases (show byy = ay + 1 ∨ ay = byy + 1 by omega) with hup | hdown
  · simp only [hup, ↓reduceIte]
    subst hup
    rw [hax, hbx]
    have hv2 : ValidPath (width - 2) height s t
        (l1 ++ (width - 2 - 1, ay) :: (width - 2 - 1, ay + 1) :: l2) := by
      rw [← hp]
      exact hv
    have hN := extend_right_up (width - 2) height s t l1 l2 ay hw1 hv2
    rw [e] at hN
    exact hN
  · have hne : ¬ byy = ay + 1 := by omega
    simp only [hne, ↓reduceIte]
    subst hdown
    rw [hax, hbx]
    have hrev : p.reverse =
        l2.reverse ++ (width - 2 - 1, byy) :: (width - 2 - 1, byy + 1) :: l1.reverse := by
      rw [hp]
      simp
    have hv2 : ValidPath (width - 2) height t s
        (l2.reverse ++ (width - 2 - 1, byy) :: (width - 2 - 1, byy + 1) :: l1.reverse) := by
      rw [← hrev]
      exact validPath_reverse hv
    have hN := extend_right_up (width - 2) height t s l2.reverse l1.reverse byy hw1 hv2
    rw [e] at hN
    exact validPath_reverse hN

/-! ## Strip of the two left columns, by reflection -/

/-- Strip of the two left columns: reflect, strip the two right columns,
reflect back. -/
def stripLeftP (w h : ℕ) (p : List Coord) : List Coord :=
  (stripRightP w h (p.map (reflectX (w - 2)))).map (reflectX w)

theorem validPath_mem_bounds {w h : ℕ} {s t : Coord} {p : List Coord} (hv : ValidPath w h s t p) :
    InBounds w h s ∧ InBounds w h t := by
  obtain ⟨-, hhead, hlast, -, hin, -, -⟩ := hv
  exact ⟨hin s (List.mem_of_mem_head? hhead), hin t (List.mem_of_getLast? hlast)⟩

theorem validPath_stripLeft (width height : ℕ) (s t : Coord) (p : List Coord)
    (hs : 2 ≤ s.1) (ht : 2 ≤ t.1) (hfree : ∃ y, y < height ∧ (2, y) ≠ s ∧ (2, y) ≠ t)
    (hv : ValidPath (width - 2) height (s.1 - 2, s.2) (t.1 - 2, t.2) p) :
    ValidPath width height s t (stripLeftP width height p) := by
  obtain ⟨y, hy, hys, hyt⟩ := hfree
  obtain ⟨⟨hsx, hsy⟩, ⟨htx, hty⟩⟩ := validPath_mem_bounds hv
  dsimp only at hsx hsy htx hty
  have hR := validPath_reflect hv
  have es : reflectX (width - 2) (s.1 - 2, s.2) = reflectX width s := by
    unfold reflectX; exact Prod.ext (by dsimp only; omega) rfl
  have et : reflectX (width - 2) (t.1 - 2, t.2) = reflectX width t := by
    unfold reflectX; exact Prod.ext (by dsimp only; omega) rfl
  rw [es, et] at hR
  have hS := validPath_stripRight width height (reflectX width s) (reflectX width t) _
    (by unfold reflectX; dsimp only; omega)
    ⟨y, hy, fun heq => hys (by
        unfold reflectX at heq
        have h1 := congrArg Prod.fst heq
        have h2 := congrArg Prod.snd heq
        dsimp only at h1 h2
        ext <;> dsimp only <;> omega),
      fun heq => hyt (by
        unfold reflectX at heq
        have h1 := congrArg Prod.fst heq
        have h2 := congrArg Prod.snd heq
        dsimp only at h1 h2
        ext <;> dsimp only <;> omega)⟩ hR
  have hB := validPath_reflect hS
  have ss : reflectX width (reflectX width s) = s := by
    unfold reflectX; exact Prod.ext (by dsimp only; omega) rfl
  have tt : reflectX width (reflectX width t) = t := by
    unfold reflectX; exact Prod.ext (by dsimp only; omega) rfl
  rw [ss, tt] at hB
  exact hB

/-! ## The solver -/

/-- One step in the normalized frame (`h ≤ w`, `s.1 ≤ t.1`), with the solver
`sol` for smaller grids. -/
def ipsNorm (sol : ℕ → ℕ → Coord → Coord → List Coord) (w h : ℕ) (s t : Coord) : List Coord :=
  if NotPrime w h then
    if 2 ≤ s.1 then stripLeftP w h (sol (w - 2) h (s.1 - 2, s.2) (t.1 - 2, t.2))
    else if t.1 + 2 < w then stripRightP w h (sol (w - 2) h s t)
    else sol 2 h s (1, rChoice s.1 s.2 h) ++
      (sol (w - 2) h (0, rChoice s.1 s.2 h) (t.1 - 2, t.2)).map (shiftX 2)
  else primeLookup w h s t

/-- The solver with fuel `n`. -/
def ipsSolve : ℕ → ℕ → ℕ → Coord → Coord → List Coord
  | 0, _, _, _, _ => []
  | n + 1, w, h, s, t =>
    if h ≤ w then
      if s.1 ≤ t.1 then ipsNorm (ipsSolve n) w h s t else (ipsNorm (ipsSolve n) w h t s).reverse
    else
      (if (swapXY s).1 ≤ (swapXY t).1 then ipsNorm (ipsSolve n) h w (swapXY s) (swapXY t)
        else (ipsNorm (ipsSolve n) h w (swapXY t) (swapXY s)).reverse).map swapXY

/-- **IPS path** of the `w × h` grid from `s` to `t`. -/
def ipsPath (w h : ℕ) (s t : Coord) : List Coord := ipsSolve (w + h) w h s t

set_option maxHeartbeats 1000000 in
theorem ipsNorm_valid (n : ℕ)
    (IH : ∀ w h s t, w + h ≤ n → InBounds w h s → InBounds w h t → s ≠ t → IsAcceptable w h s t →
      ValidPath w h s t (ipsSolve n w h s t))
    (w h : ℕ) (s t : Coord) (hsz : w + h ≤ n + 1) (hwh : h ≤ w) (hle : s.1 ≤ t.1)
    (hs : InBounds w h s) (ht : InBounds w h t) (hst : s ≠ t) (hacc : IsAcceptable w h s t) :
    ValidPath w h s t (ipsNorm (ipsSolve n) w h s t) := by
  obtain ⟨sx, sy⟩ := s
  obtain ⟨tx, ty⟩ := t
  have hs' : sx < w ∧ sy < h := hs
  have ht' : tx < w ∧ ty < h := ht
  have hle' : sx ≤ tx := hle
  have hst' : ¬ (sx = tx ∧ sy = ty) := by
    rintro ⟨e1, e2⟩
    apply hst
    rw [e1, e2]
  have hA : AccA w h sx sy tx ty := (acc_iff w h (sx, sy) (tx, ty)).mp hacc
  unfold ipsNorm
  by_cases hnp : NotPrime w h
  · simp only [hnp, ↓reduceIte]
    have hw4 : 4 ≤ w := by unfold NotPrime at hnp; omega
    by_cases hA2 : 2 ≤ sx
    · simp only [hA2, ↓reduceIte]
      obtain ⟨hsub, hfree⟩ := branchA w h sx sy tx ty hs' ht' hst' hwh hle' hnp hA hA2
      apply validPath_stripLeft w h (sx, sy) (tx, ty) _ hA2 (by show 2 ≤ tx; omega)
        (freeCol_exists 2 h sx sy tx ty hfree)
      apply IH (w - 2) h (sx - 2, sy) (tx - 2, ty) (by omega)
        (show sx - 2 < w - 2 ∧ sy < h by omega) (show tx - 2 < w - 2 ∧ ty < h by omega)
      · intro e
        obtain ⟨e1, e2⟩ := Prod.mk.inj e
        exact hst' ⟨by omega, e2⟩
      · exact (acc_iff (w - 2) h (sx - 2, sy) (tx - 2, ty)).mpr hsub
    · simp only [hA2, ↓reduceIte]
      by_cases hC : tx + 2 < w
      · simp only [hC, ↓reduceIte]
        obtain ⟨hsub, hfree⟩ :=
          branchC w h sx sy tx ty hs' ht' hst' hwh hle' hnp hA (by omega) hC
        apply validPath_stripRight w h (sx, sy) (tx, ty) _ (by show sx + 2 < w; omega)
          (freeCol_exists (w - 3) h sx sy tx ty hfree)
        apply IH (w - 2) h (sx, sy) (tx, ty) (by omega)
          (show sx < w - 2 ∧ sy < h by omega) (show tx < w - 2 ∧ ty < h by omega) hst
        exact (acc_iff (w - 2) h (sx, sy) (tx, ty)).mpr hsub
      · simp only [hC, ↓reduceIte]
        have hB := branchB w h sx sy tx ty hs' ht' hst' hwh hle' hnp hA (by omega) (by omega)
        unfold BConcl at hB
        obtain ⟨hr, hs1, hq, haccL, haccR⟩ := hB
        have hleft : ValidPath 2 h (sx, sy) (1, rChoice sx sy h)
            (ipsSolve n 2 h (sx, sy) (1, rChoice sx sy h)) := by
          apply IH 2 h (sx, sy) (1, rChoice sx sy h) (by omega)
            (show sx < 2 ∧ sy < h by omega) (show 1 < 2 ∧ rChoice sx sy h < h by omega)
          · intro e
            obtain ⟨e1, e2⟩ := Prod.mk.inj e
            exact hs1 ⟨e1, e2⟩
          · exact (acc_iff 2 h (sx, sy) (1, rChoice sx sy h)).mpr haccL
        have hright : ValidPath (w - 2) h (0, rChoice sx sy h) (tx - 2, ty)
            (ipsSolve n (w - 2) h (0, rChoice sx sy h) (tx - 2, ty)) := by
          apply IH (w - 2) h (0, rChoice sx sy h) (tx - 2, ty) (by omega)
            (show 0 < w - 2 ∧ rChoice sx sy h < h by omega)
            (show tx - 2 < w - 2 ∧ ty < h by omega)
          · intro e
            obtain ⟨e1, e2⟩ := Prod.mk.inj e
            exact hq ⟨e1, e2⟩
          · exact (acc_iff (w - 2) h (0, rChoice sx sy h) (tx - 2, ty)).mpr haccR
        exact validPath_splitV w h 1 (rChoice sx sy h) (sx, sy) (tx, ty) _ _ (by show 1 < tx; omega)
          hleft hright
  · simp only [hnp, ↓reduceIte]
    exact prime_check (w, h) (mem_primeShapes_of w h (by omega) (by omega) hnp) (sx, sy)
      ((mem_allCoords w h _).mpr hs) (tx, ty) ((mem_allCoords w h _).mpr ht) hst hacc

theorem swapXY_swapXY (v : Coord) : swapXY (swapXY v) = v := rfl

theorem ipsSolve_valid : ∀ n w h s t, w + h ≤ n → InBounds w h s → InBounds w h t → s ≠ t →
    IsAcceptable w h s t → ValidPath w h s t (ipsSolve n w h s t)
  | 0 => by
    intro w h s t hsz hs _ _ _
    have hs0 : s.1 < w ∧ s.2 < h := hs
    omega
  | n + 1 => by
    intro w h s t hsz hs ht hst hacc
    have IH := ipsSolve_valid n
    unfold ipsSolve
    by_cases hwh : h ≤ w
    · simp only [hwh, ↓reduceIte]
      by_cases hle : s.1 ≤ t.1
      · simp only [hle, ↓reduceIte]
        exact ipsNorm_valid n IH w h s t hsz hwh hle hs ht hst hacc
      · simp only [hle, ↓reduceIte]
        have hacc' : IsAcceptable w h t s :=
          (acc_iff w h t s).mpr ((accA_swap w h s.1 s.2 t.1 t.2 hs ht).mp ((acc_iff w h s t).mp hacc))
        exact validPath_reverse (ipsNorm_valid n IH w h t s hsz hwh (by omega) ht hs (Ne.symm hst) hacc')
    · simp only [hwh, ↓reduceIte]
      have hs0 : s.1 < w ∧ s.2 < h := hs
      have ht0 : t.1 < w ∧ t.2 < h := ht
      have hsT : InBounds h w (swapXY s) := show s.2 < h ∧ s.1 < w from ⟨hs0.2, hs0.1⟩
      have htT : InBounds h w (swapXY t) := show t.2 < h ∧ t.1 < w from ⟨ht0.2, ht0.1⟩
      have hstT : swapXY s ≠ swapXY t := fun e => hst (congrArg swapXY e)
      have haccT : IsAcceptable h w (swapXY s) (swapXY t) :=
        (acc_iff h w (swapXY s) (swapXY t)).mpr
          ((accA_transpose w h s.1 s.2 t.1 t.2 hs ht).mp ((acc_iff w h s t).mp hacc))
      have hq : ValidPath h w (swapXY s) (swapXY t)
          (if (swapXY s).1 ≤ (swapXY t).1 then ipsNorm (ipsSolve n) h w (swapXY s) (swapXY t)
            else (ipsNorm (ipsSolve n) h w (swapXY t) (swapXY s)).reverse) := by
        by_cases hle : (swapXY s).1 ≤ (swapXY t).1
        · simp only [hle, ↓reduceIte]
          exact ipsNorm_valid n IH h w _ _ (by omega) (by omega) hle hsT htT hstT haccT
        · simp only [hle, ↓reduceIte]
          have haccT' : IsAcceptable h w (swapXY t) (swapXY s) :=
            (acc_iff h w _ _).mpr ((accA_swap h w (swapXY s).1 (swapXY s).2 (swapXY t).1 (swapXY t).2
              hsT htT).mp ((acc_iff h w _ _).mp haccT))
          exact validPath_reverse (ipsNorm_valid n IH h w _ _ (by omega) (by omega) (by omega) htT hsT
            (Ne.symm hstT) haccT')
      have := validPath_transpose hq
      rwa [swapXY_swapXY, swapXY_swapXY] at this

/-- **The IPS path is a Hamiltonian path** for every acceptable problem. -/
theorem ipsPath_valid (w h : ℕ) (s t : Coord) (hs : InBounds w h s) (ht : InBounds w h t)
    (hst : s ≠ t) (hacc : IsAcceptable w h s t) : ValidPath w h s t (ipsPath w h s t) :=
  ipsSolve_valid (w + h) w h s t le_rfl hs ht hst hacc

end GridHam

namespace StGilbert

/-- The IPS path of the box `B` from `s` to `t` (computed at the origin,
translated to `B`). -/
def ipsBox (B : Box) (s t : Cell) : List Cell :=
  (GridHam.ipsPath B.w B.h (s.1 - B.x0, s.2 - B.y0) (t.1 - B.x0, t.2 - B.y0)).map (tr (B.x0, B.y0))

/-- The problem of `B` from `s` to `t`, at the origin, is acceptable. -/
def IpsAcc (B : Box) (s t : Cell) : Prop :=
  GridHam.IsAcceptable B.w B.h (s.1 - B.x0, s.2 - B.y0) (t.1 - B.x0, t.2 - B.y0)

instance (B : Box) (s t : Cell) : Decidable (IpsAcc B s t) := by unfold IpsAcc; infer_instance

/-- **The IPS path covers the box** for every acceptable problem, any sizes. -/
theorem ipsBox_cover {B : Box} {s t : Cell} (hs : B.mem s) (ht : B.mem t) (hst : s ≠ t)
    (hacc : IpsAcc B s t) : Cover B [(s, t)] [ipsBox B s t] := by
  obtain ⟨x0, y0, w, h⟩ := B
  obtain ⟨sx, sy⟩ := s
  obtain ⟨tx, ty⟩ := t
  simp only [Box.mem] at hs ht
  unfold IpsAcc at hacc
  simp only at hacc
  have hs' : GridHam.InBounds w h (sx - x0, sy - y0) := by
    unfold GridHam.InBounds; simp only; omega
  have ht' : GridHam.InBounds w h (tx - x0, ty - y0) := by
    unfold GridHam.InBounds; simp only; omega
  have hne : ((sx - x0, sy - y0) : Cell) ≠ (tx - x0, ty - y0) := by
    intro e
    simp only [Prod.mk.injEq] at e
    exact hst (Prod.ext (by simp only; omega) (by simp only; omega))
  have hp := GridHam.ipsPath_valid w h _ _ hs' ht' hne hacc
  have hc0 := (cover_of_validPath hp).translate (x0, y0)
  have e1 : tr (x0, y0) (sx - x0, sy - y0) = (sx, sy) := by
    simp only [tr, Prod.mk.injEq]; omega
  have e2 : tr (x0, y0) (tx - x0, ty - y0) = (tx, ty) := by
    simp only [tr, Prod.mk.injEq]; omega
  simpa only [ipsBox, List.map_cons, List.map_nil, e1, e2] using hc0

/-- With both sides at least 4, colour compatibility is acceptability. -/
theorem ipsAcc_of_compat {B : Box} {s t : Cell} (hw : 4 ≤ B.w) (hh : 4 ≤ B.h)
    (hs : B.mem s) (ht : B.mem t) (hc : Compat B s t) : IpsAcc B s t := by
  obtain ⟨x0, y0, w, h⟩ := B
  obtain ⟨sx, sy⟩ := s
  obtain ⟨tx, ty⟩ := t
  simp only [Box.mem] at hs ht hw hh
  unfold IpsAcc
  simp only
  refine ⟨?_, ?_⟩
  · unfold GridHam.ColorCompatible GridHam.parity
    unfold Compat col at hc
    simp only at hc ⊢
    by_cases hodd : (w * h) % 2 = 1
    · simp only [hodd, ↓reduceIte]
      obtain ⟨h1, h2⟩ := hc.1 (mul_mod_two_eq_one.1 hodd)
      omega
    · simp only [hodd, ↓reduceIte]
      have h1 := hc.2 (fun e => hodd (mul_mod_two_eq_one.2 e))
      omega
  · unfold GridHam.IsForbidden
    have h1 : ¬ (w = 1 ∨ h = 1) := by omega
    have h2 : ¬ (w = 2 ∨ h = 2) := by omega
    have h3 : ¬ (w = 3 ∨ h = 3) := by omega
    simp [h1, h2, h3]

end StGilbert
