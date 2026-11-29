import StGilbert.Long
open StGilbert StGilbert.Long

def runMax (P : List Cell) : ℕ := Id.run do
  let mut best := 0
  let mut cur := 0
  let mut prev : Option (Int × Int) := none
  for i in [1:P.length] do
    let a := P[i-1]!
    let b := P[i]!
    let d : Int × Int := ((b.1 : Int) - a.1, (b.2 : Int) - a.2)
    if prev == some d then cur := cur + 1 else cur := 1
    prev := some d
    if cur > best then best := cur
  return best

def rep (name : String) (B : Box) (s t : Cell) (P : Option (List Cell)) : String :=
  match P with
  | some Q => s!"{name} {B.w}x{B.h} {s}->{t}: cover {coverB B [(s, t)] [Q]} len {Q.length} maxrun {runMax Q}"
  | none => s!"{name} {B.w}x{B.h} {s}->{t}: none"

#eval IO.println (rep "lc" ⟨0,0,8,80⟩ (0,0) (0,79) (lcGo 100 ⟨0,0,8,80⟩ (0,0) (0,79)))
#eval IO.println (rep "lc" ⟨0,0,20,100⟩ (0,0) (19,0) (lcGo 200 ⟨0,0,20,100⟩ (0,0) (19,0)))
#eval IO.println (rep "lc" ⟨0,0,100,20⟩ (99,1) (0,19) (lcGo 200 ⟨0,0,100,20⟩ (99,1) (0,19)))
#eval IO.println (rep "ls" ⟨0,0,26,110⟩ (0,109) (25,102) (lsGo 200 ⟨0,0,26,110⟩ (0,109) (25,102)))
#eval IO.println (rep "ls" ⟨0,0,20,62⟩ (18,0) (2,1) (lsGo 200 ⟨0,0,20,62⟩ (18,0) (2,1)))
#eval IO.println (rep "ls" ⟨0,0,20,62⟩ (0,0) (10,30) (lsGo 200 ⟨0,0,20,62⟩ (0,0) (10,30)))
#eval IO.println (rep "lt" ⟨0,0,24,80⟩ (5,20) (18,62) (ltGo ⟨0,0,24,80⟩ (5,20) (18,62)))
#eval IO.println (rep "lt" ⟨0,0,27,80⟩ (1,39) (24,39) (ltGo ⟨0,0,27,80⟩ (1,39) (24,39)))
#eval IO.println (rep "lt" ⟨0,0,24,80⟩ (5,40) (8,40) (ltGo ⟨0,0,24,80⟩ (5,40) (8,40)))
#eval IO.println (rep "lt" ⟨0,0,24,80⟩ (5,2) (8,2) (ltGo ⟨0,0,24,80⟩ (5,2) (8,2)))
#eval IO.println (rep "lt" ⟨0,0,80,24⟩ (40,5) (40,8) (ltGo ⟨0,0,80,24⟩ (40,5) (40,8)))
