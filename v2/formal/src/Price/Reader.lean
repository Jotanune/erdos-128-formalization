import Price.Check
open Lean Elab Term L128.Fiber.Reader
namespace L128.Bound23.Price

def readDirection (b : ByteArray) : M Expr := do
  let k ← read b
  let mut terms := #[]
  for _ in [:8] do
    let x ← read b
    let c := if x % 2 == 0 then ``Int.ofNat else ``Int.negSucc
    terms := terms.push (mkApp (mkConst c) (mkRawNatLit (x/2)))
  return mkApp2 (mkConst ``Anchor.mk) (mkRawNatLit k)
     (mkAppN (mkApp (mkConst ``Vec.mk) (mkConst ``Int)) terms)

def readPlans (b : ByteArray) : M Expr := do
  unless (← read b) == 23047 do throw "Missing plan identification"
  let n ← read b
  let mut xs := #[]
  for _ in [:n] do
    let fields ← readArgs b 3
    let l ← readDirection b
    let r ← readDirection b
    let u ← readDirection b
    xs := xs.push (mkAppN (mkConst ``Plan.mk) (fields ++ #[l,r,u]))
  unless (← get) == b.size do throw "Incomplete last plan"
  return listOf ``Plan xs

elab "plansData% " f:str : term => do
  let bytes ← IO.FS.readBinFile f.getString
  match (readPlans bytes).run 0 with
  | .error msg => throwError "{msg}"
  | .ok (e,_) => return e

end L128.Bound23.Price
