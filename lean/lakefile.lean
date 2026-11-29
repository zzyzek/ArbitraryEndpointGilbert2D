/-
SPDX-License-Identifier: CC0-1.0
Dedicated to the public domain under CC0 1.0 Universal.
-/
import Lake
open Lake DSL

package «stgilbert» where

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git"

-- Itai, Papadimitriou, Szwarcfiter: Hamiltonian paths in rectangular grids
-- (`GridHam.ips_characterization`), used for small one-path boxes.
--
require grid_ham from git
  "https://github.com/zzyzek/GridHam2D-Lean" @ "45eec4d0c85c2d5b6d44a6bf032b2092536cecac"

@[default_target]
lean_lib «StGilbert» where
