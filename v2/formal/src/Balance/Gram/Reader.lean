import Balance.Gram.Positive
import Even.Binary

/-! Compact integer literal loaders. All loaded matrices are independently
checked against their signed factors. Every host total is re-evaluated. -/
namespace L128.Balance.Gram
open Lean Elab Term L128.Fiber.Reader L128.Bound23.Lanes
open L128.Bound23.Even (wordExpr toFactor)

elab "sevenBlockData% " f:str : term => do
  let b ← IO.FS.readBinFile f.getString
  unless b.size ≥ 6 do throwError "Incomplete Gram data"
  let n := wordAt b 0 2 3
  let root := wordAt b 2 2 3
  let labels := wordAt b 4 2 3
  unless b.size == 6+labels+16*n*n do throwError "Incorrect matrix length"
  let signed (offset : Nat) := mkApp (Lean.mkConst ``toFactor) (wordExpr b offset (n*n) 8 64)
  return mkApp5 (Lean.mkConst ``MatrixBlock.mk) (mkRawNatLit n) (mkRawNatLit root)
    (wordExpr b 6 labels 1 32) (signed (6+labels)) (signed (6+labels+8*n*n))

elab "sevenCostData% " f:str : term => do
  let b ← IO.FS.readBinFile f.getString
  unless b.size == 107*8 do throwError "Incorrect host count"
  return mkApp (Lean.mkConst ``toFactor) (wordExpr b 0 107 8 64)

end L128.Balance.Gram
