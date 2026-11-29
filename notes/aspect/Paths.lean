/-
SPDX-License-Identifier: CC0-1.0
Dedicated to the public domain under CC0 1.0 Universal.
-/
import StGilbert.Long

/-!
Paths for notes/aspect/aspect.html (evaluation, not proof). For each
instance: the T step the rules choose (`tCands`, first that runs) and the
rules' path. For the class-E instance 27 x 80: the proposed band layout
assembled from proven piece constructions (`onePath`, `cGo`), checked by
`coverB`.
Run: lake env lean ../notes/aspect/Paths.lean > ../notes/aspect/paths.json
-/

open StGilbert StGilbert.Two StGilbert.Long

def cellS (c : Cell) : String := "[" ++ toString c.1 ++ "," ++ toString c.2 ++ "]"
def pathS (P : List Cell) : String := "[" ++ ",".intercalate (P.map cellS) ++ "]"

def stepS : TStep → String
  | .sep sw c j => s!"[\"sep\",{sw},{c},{j}]"
  | .zoom k c r sp a => s!"[\"zoom\",{k.1},{k.2},{c},{r},{sp},{a}]"
  | .uturn k sw c r a => s!"[\"uturn\",{k.1},{k.2},{sw},{c},{r},{a}]"

def tInst (name : String) (U V : ℕ) (s t : Cell) : String :=
  let st := (tCands U V).find? fun x => (tRun (U + V + 1) U V s t x).isSome
  let P := stgRules ⟨0, 0, U, V⟩ s t
  let stS := match st with | some x => stepS x | none => "null"
  let pS := match P with | some Q => pathS Q | none => "null"
  "{\"name\":\"" ++ name ++ "\",\"U\":" ++ toString U ++ ",\"V\":" ++ toString V ++
    ",\"s\":" ++ cellS s ++ ",\"t\":" ++ cellS t ++ ",\"step\":" ++ stS ++ ",\"path\":" ++ pS ++ "}"


def lInst (name : String) (U V : ℕ) (s t : Cell) : String :=
  let pS := match longPath ⟨0, 0, U, V⟩ s t with | some Q => pathS Q | none => "null"
  "{\"name\":\"" ++ name ++ "\",\"U\":" ++ toString U ++ ",\"V\":" ++ toString V ++
    ",\"s\":" ++ cellS s ++ ",\"t\":" ++ cellS t ++ ",\"path\":" ++ pS ++ "}"

/-- Band layout on `27 × 80` with ends `(1,39)`, `(24,39)`: ML, Above, MC,
Below, MR (see fig_band), every piece of even area. Tries the two
candidate cells at each piece end. -/
def band : String := Id.run do
  let B : Box := ⟨0, 0, 27, 80⟩
  let s : Cell := (1, 39)
  let t : Cell := (24, 39)
  let ML : Box := ⟨0, 28, 8, 24⟩
  let AB : Box := ⟨0, 52, 27, 28⟩
  let MC : Box := ⟨8, 28, 10, 24⟩
  let BE : Box := ⟨0, 0, 27, 28⟩
  let MR : Box := ⟨18, 28, 9, 24⟩
  for px in [0, 1] do
    for ex in [17, 16] do
      for bx in [8, 9] do
        for rx in [26, 25] do
          let p : Cell := (px, 51)
          let q : Cell := (px, 52)
          let e1 : Cell := (ex, 52)
          let e2 : Cell := (ex, 51)
          let b1 : Cell := (bx, 28)
          let b2 : Cell := (bx, 27)
          let r1 : Cell := (rx, 27)
          let r2 : Cell := (rx, 28)
          match onePath ML p s, onePath AB q e1, cGo MC e2 b1, onePath BE r1 b2, onePath MR r2 t with
          | some P1, some P2, some P3, some P4, some P5 =>
            let P := P1.reverse ++ P2 ++ P3 ++ P4.reverse ++ P5
            if coverB B [(s, t)] [P] then
              return "{\"name\":\"band\",\"U\":27,\"V\":80,\"s\":" ++ cellS s ++ ",\"t\":" ++ cellS t ++
                ",\"boxes\":[[0,28,8,24],[0,52,27,28],[8,28,10,24],[0,0,27,28],[18,28,9,24]],\"path\":" ++ pathS P ++ "}"
          | _, _, _, _, _ => pure ()
  return "{\"name\":\"band\",\"path\":null}"

#eval IO.println ("[" ++ ",\n".intercalate
  [tInst "split" 31 22 (3, 5) (20, 17), tInst "zoom" 31 22 (2, 3) (3, 3),
   tInst "hsplit" 31 22 (3, 0) (1, 17), tInst "classE" 27 80 (1, 39) (24, 39), band,
   lInst "L_split" 24 80 (5, 20) (18, 62), lInst "L_band" 27 80 (1, 39) (24, 39),
   lInst "L_bandlow" 24 80 (5, 2) (8, 2), lInst "L_ringP" 20 100 (5, 70) (8, 70),
   lInst "L_ringO" 24 80 (3, 10) (4, 10)] ++ "]")
