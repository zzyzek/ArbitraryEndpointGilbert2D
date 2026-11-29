import StGilbert.Two
open StGilbert StGilbert.Two

/-- Every canonical W job satisfying `InvW` with sides in `[lo, hi]` and
aspect at most 3: `(jobs, jobs with no colouring, wrong covers, first
failures)`. A colouring is admissible when the ports have different colours
(ends of different colours) or both the colour other than the ends'. -/
def evalW (lo hi smax : ℕ) : ℕ × ℕ × ℕ × List (Bool × ℕ × ℕ × Cell × Cell) := Id.run do
  let mut tot := 0
  let mut bad := 0
  let mut wrong := 0
  let mut ex : List (Bool × ℕ × ℕ × Cell × Cell) := []
  for lp in [false, true] do
    for U in List.range (hi + 1) do
      for V in List.range (hi + 1) do
        if lo ≤ U ∧ lo ≤ V ∧ min U V ≤ smax ∧ U ≤ 3 * V ∧ V ≤ 3 * U ∧ U * V % 2 = 0 then
          let cells := (List.range V).flatMap fun y => (List.range U).map fun x => (x, y)
          for s in cells do
            for t in cells do
              if key5 s t < key5 t s ∧ InvW lp U V s t then
                tot := tot + 1
                let mut any := false
                for pa in [(U - 1, 0), (U - 1, 1)] do
                  for pb in [(0, V - 1), wB1 lp V] do
                    let adm := if col s = col t then col pa = 1 - col s ∧ col pb = 1 - col s
                      else col pa ≠ col pb
                    if adm then
                      match wGo (U + V) lp U V s t pa pb with
                      | some z =>
                        if coverB (boxO U V) (zJ z.2.2 s t pa pb) [z.1, z.2.1] then any := true
                        else wrong := wrong + 1
                      | none => pure ()
                if !any then
                  bad := bad + 1
                  if ex.length < 10 then ex := (lp, U, V, s, t) :: ex
  return (tot, bad, wrong, ex)

#eval evalW 4 10 10
