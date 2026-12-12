import Even.Tables
import Bound23.TermReader

/-! Compact data elaborators. Each produces constructors, elementary
decoders and literal naturals. None introduces a proof term. -/
namespace L128.Bound23.Even
open Lean Elab Term L128.Fiber.Reader L128.Bound23.Lanes

def expandWords (width group n : Nat) (words : List Nat) : Array Nat :=
  let xs := words.toArray
  let mask := 2^width - 1
  (Array.range n).map fun i =>
    (xs.getD (i/group) 0 >>> (i%group*width)) &&& mask

def toFactor (t : Array Nat) : Factor :=
  t.map fun x => if x % 2 == 0 then Int.ofNat (x/2) else Int.negSucc (x/2)

def wordExpr (b : ByteArray) (i n size group : Nat) : Expr := Id.run do
  let mut vs := #[]
  for k in [:(n+group-1)/group] do
    let x := wordAt b (i+k*size*group) (size*min group (n-k*group)) 24
    vs := vs.push (mkRawNatLit x)
  return mkApp4 (Lean.mkConst ``expandWords) (mkRawNatLit (8*size))
    (mkRawNatLit group) (mkRawNatLit n) (listOf ``Nat vs)

elab "kernelData% " f:str : term => do
  let b ← IO.FS.readBinFile f.getString
  unless b.size ≥ 6 do throwError "Incomplete Gram data"
  let n := wordAt b 0 2 3
  let root := wordAt b 2 2 3
  let labels := wordAt b 4 2 3
  unless b.size == 6+labels+224*n*n do throwError "Incorrect matrix length"
  return mkApp4 (Lean.mkConst ``Kernel.mk) (mkRawNatLit n) (mkRawNatLit root)
    (wordExpr b 6 labels 1 32) (wordExpr b (6+labels) (n*n) 224 32)

elab "factorData% " f:str : term => do
  let b ← IO.FS.readBinFile f.getString
  unless b.size % 6 == 0 do throwError "Partial factor"
  return mkApp (Lean.mkConst ``toFactor) (wordExpr b 0 (b.size/6) 6 256)

elab "targetData% " f:str : term => do
  let b ← IO.FS.readBinFile f.getString
  unless b.size == 410*224 do throwError "Incorrect host count"
  return wordExpr b 0 410 224 32

end L128.Bound23.Even
