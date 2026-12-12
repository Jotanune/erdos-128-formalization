import Accord.Table
namespace L128.Bound23.Lanes.Accord
open Lean Elab L128.Fiber.Reader

def parseBoard (b : ByteArray) : M Expr := do
  unless (← read b) == 23004 do throw "Bad version"
  let key ← wide b
  let mut data := #[]
  for _ in [:80] do
    data := data.push (mkRawNatLit (← wide b))
  unless (← get) == b.size do throw "Unexpected trailing bytes"
  return mkApp2 (mkConst ``Board.mk) (mkRawNatLit key) (listOf ``Nat data)

elab "accordData% " f:str : term => do
  let bytes ← IO.FS.readBinFile f.getString
  match (parseBoard bytes).run 0 with
  | .error msg => throwError "{msg}"
  | .ok (e,_) => return e

end L128.Bound23.Lanes.Accord

