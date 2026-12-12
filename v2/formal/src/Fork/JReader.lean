import Fork.Reader
import Fork.Joint
open Lean Elab Term L128.Fiber.Reader

namespace L128.Bound23.Price.Fork.Read

def BBool (b : ByteArray) : M Expr := do
  let k ← read b
  unless k<2 do throw "Bad Boolean"
  return mkConst (if k==1 then ``Bool.true else ``Bool.false)
def BBlend (b : ByteArray) : M Expr := do
  return mkApp2 (mkConst ``Blend.mk) (← nat b) (← BRow b)
def BShield (b : ByteArray) : M Expr := do
  match ← read b with
  | 0 => return mkApp2 (mkConst ``Shield.two) (← BBlend b) (← BBlend b)
  | 1 => return mkApp (mkConst ``Shield.affine) (mkAppN (mkConst ``CoverCost.mk) (← readArgs b 6))
  | _ => throw "Unknown protection"
def BSupply (b : ByteArray) : M Expr := do
  return mkApp2 (mkConst ``Supply.mk) (← BBlend b) (← BShield b)
def BBoost (b : ByteArray) : M Expr := do
  match ← read b with
  | 0 => return mkApp (mkConst ``Boost.nonneg) (← BBlend b)
  | 1 => return mkConst ``Boost.slope
  | 2 => return mkApp (mkConst ``Boost.deficit) (← nat b)
  | _ => throw "Unknown multiplier"
def BAnchor (b : ByteArray) : M Expr := do
  let l ← BBlend b
  let r ← BBlend b
  let q ← readArgs b 3
  return mkAppN (mkConst ``Anchor.mk) (#[l,r]++q++#[← BBlend b,← BShield b])
def BRecipe (b : ByteArray) : M Expr := do
  match ← read b with
  | 0 => return mkApp3 (mkConst ``Recipe.quota) (← BSupply b) (← BBoost b) (← BBool b)
  | 1 => return mkApp (mkConst ``Recipe.even) (← BSupply b)
  | 2 => return mkApp (mkConst ``Recipe.joint) (← BAnchor b)
  | 3 => return mkApp (mkConst ``Recipe.fixed) (← BBlend b)
  | 4 => return mkApp2 (mkConst ``Recipe.kept) (← BBlend b) (← BBoost b)
  | 5 => return mkApp (mkConst ``Recipe.top) (← BBoost b)
  | 6 => return mkApp (mkConst ``Recipe.bottom) (← BBoost b)
  | _ => throw "Unknown action"
def BRule (b : ByteArray) : M Expr := do
  return mkApp3 (mkConst ``RuleLine.mk) (← BBool b) (← nat b) (← BRecipe b)
def BHalf (b : ByteArray) : M Expr := do
  return mkApp2 (mkConst ``HalfCheck.mk) (← many b ``RuleLine (BRule b)) (← BMajorant b)
def BJoint (b : ByteArray) : M Expr := do
  return mkAppN (mkConst ``Joint.mk)
    #[← BStamp b,← BBool b,← BBlend b,← BTable b,← BHalf b,← BHalf b,← many b ``Ticket (BT b)]

elab "jointData% " f:str : term => do
  let b ← IO.FS.readBinFile f.getString
  match (file b 23082 ``Joint BJoint).run 0 with
  | .error msg => throwError "{msg}"
  | .ok (e,_) => return e

end L128.Bound23.Price.Fork.Read
