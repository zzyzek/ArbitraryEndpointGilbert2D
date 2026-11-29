import StGilbert.Long
open StGilbert StGilbert.Long

/-- Random states (xorshift), aspect above 9/4: count paths that pass `coverB`. -/
def batch (seed cnt : ℕ) : String := Id.run do
  let mut st := seed
  let mut ok := 0
  let mut bad := 0
  let mut tot := 0
  let mut ex : List String := []
  let mut i := 0
  while tot < cnt ∧ i < 100 * cnt do
    i := i + 1
    st := (st * 1103515245 + 12345) % 2147483648
    let U := 20 + st % 11
    st := (st * 1103515245 + 12345) % 2147483648
    let V := (9 * U) / 4 + 1 + st % (4 * U)
    st := (st * 1103515245 + 12345) % 2147483648
    let sx := st % U
    st := (st * 1103515245 + 12345) % 2147483648
    let sy := st % V
    st := (st * 1103515245 + 12345) % 2147483648
    let tx := st % U
    st := (st * 1103515245 + 12345) % 2147483648
    let ty := st % V
    let B : Box := ⟨0, 0, U, V⟩
    let s : Cell := (sx, sy)
    let t : Cell := (tx, ty)
    if s ≠ t ∧ decide (Compat B s t) then
      tot := tot + 1
      match longPath B s t with
      | some P => if coverB B [(s, t)] [P] then ok := ok + 1 else bad := bad + 1
      | none =>
        bad := bad + 1
        if ex.length < 10 then ex := ex ++ [s!"{U}x{V} {s} {t}"]
  return s!"states {tot} ok {ok} bad {bad} {ex}"

#eval IO.println (batch 11 3000)
