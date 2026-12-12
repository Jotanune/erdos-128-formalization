import Bound23.Sums
import Verify.ReadFiber

namespace L128.Bound23.Lanes
open Lean Elab Term L128.Fiber.Reader

/- Decoding constructs lists of terms containing only literals. Binary
   splitting avoids the quadratic cost of repeated single-byte shifts. -/
def wordAt (b : ByteArray) (i n : Nat) : Nat → Nat
  | 0 => 0
  | fuel+1 => if n == 8 then (b.extract i (i+8)).toUInt64LE!.toNat
  else if n < 8 then Id.run do
    let mut x := 0
    for j in [:n] do x := (x <<< 8) + b[i+n-1-j]!.toNat
    return x
  else
    let m := max (n/2/8) 1 * 8
    wordAt b i m fuel + (wordAt b (i+m) (n-m) fuel <<< (8*m))

def wide (b : ByteArray) : M Nat := do
  let i ← get
  unless i+2 ≤ b.size do throw "Missing word"
  let n := b[i]!.toNat + 256*b[i+1]!.toNat
  unless i+2+n ≤ b.size do throw "Truncated word"
  set (i+2+n)
  return wordAt b (i+2) n 24

def readTerms (b : ByteArray) : M Expr := do
  unless (← read b) == 23003 do throw "Bad version"
  let n ← read b
  let mut xs := #[]
  for _ in [:n] do
    let g ← read b
    let i ← read b
    let sign ← read b
    unless sign < 2 do throw "Bad sign"
    let num ← read b
    let den ← read b
    let w ← wide b
    let f := Lean.mkConst (if sign == 1 then ``Bool.true else ``Bool.false)
    xs := xs.push (mkAppN (Lean.mkConst ``L128.Bound23.Lanes.Term.mk)
      #[mkRawNatLit g,mkRawNatLit i,f,mkRawNatLit num,mkRawNatLit den,mkRawNatLit w])
  unless (← get) == b.size do throw "Trailing integers"
  return listOf ``L128.Bound23.Lanes.Term xs

elab "termsData% " f:str : term => do
  let bytes ← IO.FS.readBinFile f.getString
  match (readTerms bytes).run 0 with
  | .error msg => throwError "{msg}"
  | .ok (e,_) => return e

end L128.Bound23.Lanes
