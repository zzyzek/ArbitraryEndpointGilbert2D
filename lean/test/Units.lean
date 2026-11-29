/-
SPDX-License-Identifier: CC0-1.0
Dedicated to the public domain under CC0 1.0 Universal.
-/
import StGilbert.FullMain
open StGilbert

/-! Unit test vectors for parts that whole paths rarely reach. Input lines:
`T U V sx sy tx ty k1 k2 sw c r a` (`Two.tRun` on a U-turn step) and
`R U V sx sy tx ty` (`Long.ringCan (U + V + 1)`). Output: the line, then
`none` or the length and hash of the path (see Vectors.lean).

usage: lake env lean --run test/Units.lean INPUT -/

def hashPath (P : List Cell) : ℕ :=
  P.foldl (fun h c => (h * 1000003 + 65536 * c.1 + c.2) % 1000000007) 0

def showRes : Option (List Cell) → String
  | none => "none"
  | some P => s!"{P.length} {hashPath P}"

def main (args : List String) : IO Unit := do
  let src ← IO.FS.readFile (args.headD "units.txt")
  for line in src.splitOn "\n" do
    match line.splitOn " " with
    | "T" :: rest =>
      match rest.filterMap String.toNat? with
      | [U, V, sx, sy, tx, ty, k1, k2, sw, c, r, a] =>
        let st := Two.TStep.uturn (k1 == 1, k2 == 1) (sw == 1) c r (a == 1)
        IO.println s!"{line} {showRes (Two.tRun (U + V + 1) U V (sx, sy) (tx, ty) st)}"
      | _ => pure ()
    | "R" :: rest =>
      match rest.filterMap String.toNat? with
      | [U, V, sx, sy, tx, ty] =>
        IO.println s!"{line} {showRes (Long.ringCan (U + V + 1) U V (sx, sy) (tx, ty))}"
      | _ => pure ()
    | _ => pure ()
