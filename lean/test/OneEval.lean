import StGilbert.One
open StGilbert

/-- Every S state on `w × h` boxes with origin `(o, 0)` up to side `N`:
`(states, failures, first failures)`. -/
def evalOne (N : ℕ) : ℕ × ℕ × List (ℕ × ℕ × ℕ × Cell × Cell) := Id.run do
  let mut tot := 0
  let mut bad := 0
  let mut ex : List (ℕ × ℕ × ℕ × Cell × Cell) := []
  for w in List.range (N + 1) do
    for h in List.range (N + 1) do
      if 4 ≤ w ∧ 4 ≤ h ∧ w ≤ 3 * h ∧ h ≤ 3 * w then
        for o in [0, 1] do
          let B : Box := ⟨o, 0, w, h⟩
          let cells := (List.range h).flatMap fun y => (List.range w).map fun x => (o + x, y)
          for pi in cells do
            if (nearK B pi).isSome then
              for x in cells do
                if x ≠ pi ∧ Compat B pi x then
                  tot := tot + 1
                  let ok := match onePath B pi x with
                    | some P => coverB B [(pi, x)] [P]
                    | none => false
                  if !ok then
                    bad := bad + 1
                    if ex.length < 10 then ex := (o, w, h, pi, x) :: ex
  return (tot, bad, ex)

#eval evalOne 16
