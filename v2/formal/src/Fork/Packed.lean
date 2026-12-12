import Fork.JReader
open Lean Elab Term L128.Fiber.Reader

/- Packed integer rows avoid long elaboration of dense constructor lists.
   As in JReader, only data are generated. -/
namespace L128.Bound23.Price.Fork.Read

def unpack (n bits word : ℕ) : Row := Array.ofFn fun i : Fin n =>
  let z := (word >>> (bits*i.val)) % (1 <<< bits)
  if z%2 = 0 then Int.ofNat (z/2) else Int.negSucc (z/2)

def packedRow (b : ByteArray) : M Expr := do
  let n ← read b
  let mut w := 1
  let mut v := #[]
  for _ in [:n] do
    let x ← Lanes.wide b
    v := v.push x
    w := max w (x.log2+1)
  let a := v.foldr (fun z k => (k <<< w) + z) 0
  return mkApp3 (mkConst ``unpack) (mkRawNatLit n) (mkRawNatLit w) (mkRawNatLit a)

def packedFactor (b : ByteArray) : M Expr := do
  return mkApp2 (mkConst ``Factor.mk) (← nat b) (← packedRow b)

def packedHalf (b : ByteArray) : M Expr := do
  let terms ← many b ``RuleLine (BRule b)
  let d ← nat b
  let fs ← many b ``Factor (packedFactor b)
  let done ← BBool b
  return mkApp2 (mkConst ``HalfCheck.mk) terms (mkApp3 (mkConst ``Majorant.mk) d fs done)

def packedJoint (b : ByteArray) : M Expr := do
  let f ← BStamp b
  let small ← BBool b
  let p ← BBlend b
  let a := mkApp (mkConst ``table) (← many b ``Row (packedRow b))
  return mkAppN (mkConst ``Joint.mk)
    #[f,small,p,a,← packedHalf b,← packedHalf b,← many b ``Ticket (BT b)]

elab "packedData% " f:str : term => do
  let b ← IO.FS.readBinFile f.getString
  match (file b 23082 ``Joint packedJoint).run 0 with
  | .error msg => throwError "{msg}"
  | .ok (e,_) => return e

end L128.Bound23.Price.Fork.Read

