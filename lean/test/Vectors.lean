/-
SPDX-License-Identifier: CC0-1.0
Dedicated to the public domain under CC0 1.0 Universal.
-/
import StGilbert.FullMain
open StGilbert

/-! Test vectors for the reference implementations: for each line
`w h sx sy tx ty` of the input file, the length of `stgFull` and a hash of
its cells (`h ← (h * 1000003 + 65536 x + y) mod 1000000007`).

usage: lake env lean --run test/Vectors.lean INSTANCES -/

def hashPath (P : List Cell) : ℕ :=
  P.foldl (fun h c => (h * 1000003 + 65536 * c.1 + c.2) % 1000000007) 0

def main (args : List String) : IO Unit := do
  let src ← IO.FS.readFile (args.headD "inst.txt")
  for line in src.splitOn "\n" do
    let ws := (line.splitOn " ").filterMap String.toNat?
    match ws with
    | [w, h, sx, sy, tx, ty] =>
      let P := stgFull ⟨0, 0, w, h⟩ (sx, sy) (tx, ty)
      IO.println s!"{w} {h} {sx} {sy} {tx} {ty} {P.length} {hashPath P}"
    | _ => pure ()
