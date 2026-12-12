import Verify.Fiber
import Lean.Elab.Term

/-! Data-only elaborator. Returns constructors and literal naturals.
Checks of the arithmetic are by kernel reduction on those literals. -/
namespace L128.Fiber
open Lean Elab Term

structure Pack where
  head : Head
  cells : List Cell

def Pack.verify (p : Pack) : Bool := check p.head p.cells

def Pack.excluded (p : Pack) : Prop :=
  ∀ P L, (∀ a ∈ p.cells, CellOK P L a) → mass P p.cells = 1 →
    0 ≤ form main P L p.cells → 0 ≤ form extra P L p.cells → False

theorem Pack.certified (p : Pack) (hc : p.verify = true) : p.excluded :=
  exclude hc

namespace Reader
abbrev M := StateT Nat (Except String)

def read (b : ByteArray) : M Nat := do
  let i ← get
  if i+2 > b.size then throw "Missing field"
  let n := b[i]!.toNat + 256 * b[i+1]!.toNat
  let j := i+2+n
  if j > b.size then throw "Incomplete field"
  set j
  let mut v := 0
  for k in [:n] do
    v := (v <<< 8) + b[j-1-k]!.toNat
  return v

def readArgs (b : ByteArray) (n : Nat) : M (Array Expr) := do
  let mut args := #[]
  for _ in [:n] do args := args.push (mkRawNatLit (← read b))
  return args

def listOf (ty : Name) (xs : Array Expr) : Expr :=
  let t := Lean.mkConst ty
  let nil := mkApp (Lean.mkConst ``List.nil [.zero]) t
  let cons := mkApp (Lean.mkConst ``List.cons [.zero]) t
  xs.foldr (fun x z => mkApp2 cons x z) nil

def parse (b : ByteArray) : M Expr := do
  unless (← read b) == 12802 do throw "Bad version"
  let head := mkAppN (Lean.mkConst ``Head.mk) (← readArgs b 4)
  unless (← read b) == 1031 do throw "Expected 1031 global cells"
  let mut cells := #[]
  let mut seen : Std.HashSet Nat := {}
  for i in [:1031] do
    let g ← read b
    unless i == g do throw "Invalid global index"
    let c := mkAppN (Lean.mkConst ``Coeff.mk) (← readArgs b 4)
    let p ← read b
    let n ← read b
    if n > 6 then throw "Invalid number of roots"
    let mut rs := #[]
    for _ in [:n] do
      let r ← read b
      if r >= 4620 || seen.contains r then throw "Invalid root index"
      seen := seen.insert r
      let m ← read b
      let d := mkAppN (Lean.mkConst ``Coeff.mk) (← readArgs b 4)
      let lo ← read b
      let hi ← read b
      rs := rs.push (mkApp5 (Lean.mkConst ``Root.mk) (mkRawNatLit r)
        (mkRawNatLit m) d (mkRawNatLit lo) (mkRawNatLit hi))
    cells := cells.push (mkApp4 (Lean.mkConst ``Cell.mk) (mkRawNatLit g) c (mkRawNatLit p)
      (listOf ``Root rs))
  unless seen.size == 4620 && (← get) == b.size do throw "Incomplete table or trailing data"
  return mkApp2 (Lean.mkConst ``Pack.mk) head (listOf ``Cell cells)

elab "fiberData% " f:str : term => do
  let bytes ← IO.FS.readBinFile f.getString
  match (parse bytes).run 0 with
  | .error msg => throwError "{msg}"
  | .ok (e,_) => return e

end Reader
end L128.Fiber
