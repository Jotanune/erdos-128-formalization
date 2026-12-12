import Operator.Mask
import Bound23.TermReader

namespace L128.Bound23.Operator

def scaled (a : ℤ) (b : ℕ) : ℚ := a/(b:ℚ)

namespace Parse
open Lean Elab Term L128.Fiber.Reader L128.Bound23.Lanes

def number (b : ByteArray) : M Expr := do return mkRawNatLit (← read b)
def integer (b : ByteArray) : M Expr := do
  let z ← read b
  return mkApp (mkConst (if z%2 == 0 then ``Int.ofNat else ``Int.negSucc)) (mkRawNatLit (z/2))
def ratio (b : ByteArray) : M Expr := do
  return mkApp2 (mkConst ``scaled) (← integer b) (← number b)

def pack (b : ByteArray) : M Expr := do
  let width ← number b
  let n ← read b
  let i ← get
  unless i+n ≤ b.size do throw "Incomplete integer"
  set (i+n)
  return mkApp2 (mkConst ``Packed.mk) width (mkRawNatLit (wordAt b i n 28))

def base (b : ByteArray) : M Expr := do
  let head ← readArgs b 3
  return mkAppN (mkConst ``Base.mk) (head ++ #[← pack b,← pack b,← number b,← pack b])
def part (b : ByteArray) : M Expr := do
  return mkAppN (mkConst ``Part.mk) #[← number b,← ratio b,← pack b,← pack b,← pack b]
def layer (b : ByteArray) : M Expr := do
  return mkAppN (mkConst ``Layer.mk) #[← pack b,← pack b,← pack b,← pack b,
    ← integer b,← integer b,← integer b]
def square (b : ByteArray) : M Expr := do
  return mkAppN (mkConst ``Squares.mk) #[← number b,← number b,← pack b,← pack b]
def decomp (b : ByteArray) : M Expr := do
  let f ← base b
  let l ← ratio b
  let h ← ratio b
  let a ← part b
  let flag ← read b
  unless flag < 2 do throw "Bad correction"
  let other ← if flag == 1 then pure (mkApp (mkConst ``Option.none [.zero]) (mkConst ``Part))
    else do pure (mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``Part) (← part b))
  let p := mkAppN (mkConst ``Pair.mk) #[f,l,h,a,other]
  let t := mkAppN (mkConst ``Stencil.mk) #[p,← number b,← layer b,← layer b]
  let j ← square b
  let k ← if flag == 1 then pure j else square b
  return mkApp3 (mkConst ``Decomp.mk) t j k
def all (b : ByteArray) : M Expr := do
  unless (← read b) == 23083 do throw "Bad header"
  let n ← read b
  let mut ds := #[]
  for _ in [:n] do ds := ds.push (← decomp b)
  unless (← get) == b.size do throw "Trailing integers"
  return listOf ``Decomp ds
elab "operatorData% " f:str : term => do
  let bytes ← IO.FS.readBinFile f.getString
  match (all bytes).run 0 with
  | .error msg => throwError "{msg}"
  | .ok (e,_) => return e

end Parse

theorem valid_table {ds : List Decomp} (ha : ds.all Decomp.test = true)
    (hb : ds.all (fun d => d.stencil.test) = true) :
    ∀ x ∈ ds.map Decomp.stencil, x.Valid := by
  intro x hx
  obtain ⟨d,h,rfl⟩ := List.mem_map.mp hx
  exact ⟨decompose (List.all_eq_true.mp ha d h),List.all_eq_true.mp hb d h⟩

end L128.Bound23.Operator
#print axioms L128.Bound23.Operator.valid_table
