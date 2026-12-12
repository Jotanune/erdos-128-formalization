import Chambers.Types
import Even.Binary

namespace L128.Bound23.Price.Chambers
open Lean Elab Term L128.Fiber.Reader L128.Bound23.Lanes

def wire (a : Array ℕ) (i : ℕ) := a[i]?.getD 0
def signed (a : Array ℕ) (i : ℕ) : ℤ :=
  let v := wire a i
  if v%2 = 0 then Int.ofNat (v/2) else Int.negSucc (v/2)

def unpackClass (a : Array ℕ) (k : ℕ) : Profile :=
  ⟨signed a k,signed a (k+1),signed a (k+2),signed a (k+3)⟩

def unpackAtom (x : ℕ) : Atom :=
  if x < 64 then .mass (x/8) (x%8)
  else if x = 64 then .internal else if x = 65 then .between
  else if x = 66 then .reserve else .fresh

def unpackTerm (a : Array ℕ) (k : ℕ) : Chambers.Term :=
  ⟨unpackAtom (wire a k),unpackAtom (wire a (k+1)),signed a (k+2),signed a (k+3)⟩

def unpackTicket (a : Array ℕ) : Ticket :=
  let n := wire a 4
  let sz := wire a 5
  let s : Shape := ⟨wire a 0 != 0,wire a 1,wire a 2,wire a 3,
    (Array.range 64).map (fun i => wire a (8+i)),
    (Array.range n).map (fun i => unpackClass a (72+4*i))⟩
  ⟨s,wire a 6,wire a 7,(List.range sz).map (fun i => unpackTerm a (72+4*n+4*i))⟩

elab "ticketData% " f:str : term => do
  let b ← IO.FS.readBinFile f.getString
  unless b.size ≥ 72*24 do throwError "Incomplete ticket"
  let n := wordAt b (4*24) 24 24
  let sz := wordAt b (5*24) 24 24
  unless b.size = 24*(72+4*n+4*sz) do throwError "Length mismatch"
  return mkApp (mkConst ``unpackTicket) (Even.wordExpr b 0 (b.size/24) 24 32)

end L128.Bound23.Price.Chambers
