/-
SPDX-License-Identifier: CC0-1.0
Dedicated to the public domain under CC0 1.0 Universal.
-/
import StGilbert.FastScan
import StGilbert.TwoLeafData

/-!
# Block checks of the stored W covers

A row value `e = (bitA, bitB, flag, n1, m1, m2)` of the W table stores two
move words: the first path has `n1` moves with digits of `m1`, the second
`U V - n1 - 2` moves with digits of `m2` (`wTabE`). `runE U V e` checks that
every block of equal moves of both words has at most 8 moves. The kernel
checks of the whole table are in `RunsWChk*.lean` and `RunsWAll.lean`.
-/

namespace StGilbert.Two

/-- Every block of both stored move words of row value `e` has at most 5
moves, and the pair has turn density at least 1/4 (`4 * turns ≥ U * V`). -/
def runE (U V : ℕ) (e : ℕ × ℕ × Bool × ℕ × ℕ × ℕ) : Bool :=
  let d1 := digits e.2.2.2.1 e.2.2.2.2.1
  let d2 := digits (U * V - e.2.2.2.1 - 2) e.2.2.2.2.2
  runFast 5 d1 && runFast 5 d2 && decide (U * V ≤ 4 * (turnsL d1 + turnsL d2))

/-- `runE` of a row `(key5 a b, e)`. -/
def runRow (U V : ℕ) (row : ℕ × ℕ × ℕ × Bool × ℕ × ℕ × ℕ) : Bool := runE U V row.2

/-- All rows of a table entry pass `runE`; the entry key is
`lp * 4096 + U * 64 + V`. -/
def wRunKey (kr : ℕ × List (ℕ × ℕ × ℕ × Bool × ℕ × ℕ × ℕ)) : Bool :=
  kr.2.all (runRow (kr.1 % 4096 / 64) (kr.1 % 64))

end StGilbert.Two
