import Chambers.Checks
import Chambers.TicketData

/-! Compact encodings. Each elaborator emits constructor data only. -/
namespace L128.Bound23.Price.Chambers
open Lean Elab Term L128.Fiber.Reader L128.Bound23.Lanes

def unpackWord (x : ℕ) : Mon :=
  let v (i : ℕ) := (x >>> (4*i)) &&& 15
  ⟨v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8⟩

def unpackWitness (a : Array ℕ) (k : ℕ) : Witness :=
  ⟨unpackWord (wire a k),signed a (k+1),signed a (k+2),signed a (k+3)⟩

def unpackBlocks (a : Array ℕ) : ℕ → ℕ → List Block × ℕ
  | 0,k => ([],k)
  | n+1,k =>
    let code := wire a k
    let d := wire a (k+1)
    let r := wire a (k+2)
    let rows := (List.range r).map fun i =>
      (Array.range d).map fun j => signed a (k+3+d*i+j)
    let tail := unpackBlocks a n (k+3+d*r)
    (⟨code,d,rows⟩::tail.1,tail.2)

def unpackEvidence (a b : Array ℕ) : Evidence :=
  let l := unpackBlocks a (wire a 0) 1
  let m := unpackBlocks a (wire a l.2) (l.2+1)
  let r := unpackBlocks a (wire a m.2) (m.2+1)
  ⟨(fun i => if i = 1 then m.1 else if i = 0 then l.1 else r.1),
    (List.range (b.size/4)).map fun i => unpackWitness b (4*i)⟩

elab "chamberData% " f:str : term => do
  let b ← IO.FS.readBinFile f.getString
  unless b.size ≥ 8 do throwError "Incomplete certificate"
  let n := wordAt b 0 8 24
  let off := 8+8*n
  unless b.size ≥ off && (b.size-off)%96 == 0 do throwError "Length mismatch"
  return mkApp2 (mkConst ``unpackEvidence)
    (Even.wordExpr b 8 n 8 128)
    (Even.wordExpr b off ((b.size-off)/24) 24 32)

end L128.Bound23.Price.Chambers
