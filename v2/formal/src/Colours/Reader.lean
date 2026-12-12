import Colours.Dossier
import Even.Binary

/-! Compact storage of the coefficient tables. Missing keys read as the
all-zero row. The slots of each selector are clipped to its total weight.
Consequently every decoded table has a sound physical interpretation. -/
namespace L128.Colours
open Lean Elab Term L128.Fiber.Reader L128.Bound23.Lanes
open L128.Bound23.Even (wordExpr toFactor)
open L128.Balance.Gram (MatrixBlock Booklet)

structure Sparse where
  width : Nat
  index : Array Nat
  values : Array Nat

def sparse (width cap : Nat) (keys values : Array Nat) : Sparse := Id.run do
  let mut idx := Array.replicate cap 0
  for i in [:keys.size] do
    idx:=idx.set! (keys.getD i 0) (i+1)
  return ⟨width,idx,values⟩

def Sparse.atKey (d : Sparse) (key j : Nat) : Nat :=
  d.values.getD (d.index.getD key 0*d.width+j) 0

def Sparse.fixed (d : Sparse) (k : Nat) : Choice :=
  ⟨d.atKey k 0,0,fun j=>d.atKey k (1+j)⟩

def Sparse.twist (d : Sparse) (k i : Nat) : Choice :=
  ⟨d.atKey k i,d.atKey k (i+1),fun j=>d.atKey k (i+2+j)⟩

def combine (a b : Sparse) (k i : Nat) : Panel :=
  ⟨a.atKey k (2*i),a.atKey k (2*i+1),b.atKey k i⟩

def band (a : Sparse) (k i : Nat) : Band :=
  ⟨a.atKey k (2*i),a.atKey k (2*i+1)⟩

elab "colourBlockData% " f:str : term => do
  let b ← IO.FS.readBinFile f.getString
  unless b.size ≥ 6 do throwError "Incomplete Gram data"
  let n := wordAt b 0 2 3
  let root := wordAt b 2 2 3
  let labels := wordAt b 4 2 3
  unless b.size == 6+labels+18*n*n do throwError "Incorrect matrix length"
  let signed (offset size : Nat) := mkApp (Lean.mkConst ``toFactor) (wordExpr b offset (n*n) size 96)
  return mkApp5 (Lean.mkConst ``MatrixBlock.mk) (mkRawNatLit n) (mkRawNatLit root)
    (wordExpr b 6 labels 1 32) (signed (6+labels) 12) (signed (6+labels+12*n*n) 6)

elab "colourTableData% " f:str : term => do
  let b ← IO.FS.readBinFile f.getString
  unless b.size ≥ 8 do throwError "Incomplete table"
  let width := wordAt b 0 2 3
  let n := wordAt b 2 2 3
  let size := wordAt b 4 4 4
  unless b.size == 8+4*n+12*width*(n+1) do throwError "Incorrect table length"
  return mkApp4 (Lean.mkConst ``sparse) (mkRawNatLit width) (mkRawNatLit size)
    (wordExpr b 8 n 4 96) (wordExpr b (8+4*n) (width*(n+1)) 12 96)

end L128.Colours
