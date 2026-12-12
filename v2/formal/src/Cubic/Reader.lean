import Cubic.Cache

/- The decoder only elaborates literal integers. The soundness proof
   quantifies over arbitrary values of every decoded field. -/
namespace L128.Bound23.Cubic
namespace Reader
open Lean Elab Term L128.Fiber.Reader L128.Bound23.Operator.Parse

def vec (b : ByteArray) : M Expr := do
  return mkApp2 (mkConst ``tape) (← number b) (← pack b)

def panel (b : ByteArray) : M Expr := do
  return mkAppN (mkConst ``Panel.mk) #[← integer b,← integer b,← integer b,← vec b,← vec b]

def rule (b : ByteArray) : M Expr := do
  return mkAppN (mkConst ``Rule.mk) #[← base b,← number b,← integer b,← integer b,← integer b,
    ← vec b,← vec b,← vec b,← vec b,← vec b,← vec b,← vec b,← vec b,← panel b,← panel b]

def rules (b : ByteArray) : M Expr := do
  unless (← read b) == 23086 do throw "Bad cubic rule header"
  let n ← read b
  let mut ds := #[]
  for _ in [:n] do ds := ds.push (← rule b)
  unless (← get) == b.size do throw "Unexpected cubic data"
  return listOf ``Rule ds

elab "cubicData% " f:str : term => do
  let bytes ← IO.FS.readBinFile f.getString
  match (rules bytes).run 0 with
  | .error msg => throwError "{msg}"
  | .ok (e,_) => return e

end Reader
end L128.Bound23.Cubic
