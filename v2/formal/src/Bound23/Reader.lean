import Bound23.Sweep
import Verify.ReadFiber

/- Data only. The elaborator emits a literal list of constructor expressions.
   No theorem is emitted by the reader. Every payment is checked in Lean. -/
namespace L128.Bound23
open Lean Elab Term L128.Fiber.Reader
open L128.Universal.Price

def readPoint (b : ByteArray) : M Expr := do
  let root ← read b
  let mut args := #[]
  for _ in [:7] do
    let x ← read b
    let c := if x % 2 == 0 then ``Int.ofNat else ``Int.negSucc
    args := args.push (mkApp (Lean.mkConst c) (mkRawNatLit (x/2)))
  return mkApp2 (Lean.mkConst ``Point.mk) (mkRawNatLit root) (mkAppN (Lean.mkConst ``Raw.mk) args)

def readRules (b : ByteArray) : M Expr := do
  unless (← read b) == 23001 do throw "Bad version"
  let n ← read b
  let mut xs := #[]
  let prod := Lean.mkConst ``Prod [.zero,.zero]
  let mk := Lean.mkConst ``Prod.mk [.zero,.zero]
  let a := Lean.mkConst ``Nat
  let c := Lean.mkConst ``Point
  let ty := mkApp2 prod a c
  let ty' := mkApp2 prod a ty
  for _ in [:n] do
    let ns ← readArgs b 5
    let l ← readPoint b
    let r ← readPoint b
    let q ← read b
    let mut opt := mkApp (Lean.mkConst ``Option.none [.zero]) ty'
    if q == 1 then
      let i ← read b
      let j ← read b
      let m ← readPoint b
      let v := mkApp4 mk a c (mkRawNatLit j) m
      let u := mkApp4 mk a ty (mkRawNatLit i) v
      opt := mkApp2 (Lean.mkConst ``Option.some [.zero]) ty' u
    else
      unless q == 0 do throw "Unknown shape"
    xs := xs.push (mkAppN (Lean.mkConst ``Rule.mk) (ns ++ #[l,r,opt]))
  unless (← get) == b.size do throw "Trailing integers"
  return listOf ``Rule xs

elab "ruleData% " f:str : term => do
  let bytes ← IO.FS.readBinFile f.getString
  match (readRules bytes).run 0 with
  | .error msg => throwError "{msg}"
  | .ok (e,_) => return e

end L128.Bound23
