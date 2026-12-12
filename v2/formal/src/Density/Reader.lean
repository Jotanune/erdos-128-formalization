import Density.Account
import Even.Binary

/-! Compact input. Only literal naturals and applications of the transparent
decoders below are elaborated. No proof input is supplied. -/
namespace L128.Density
open Lean Elab Term L128.Fiber.Reader L128.Bound23.Lanes
open L128.Bound23.Even (wordExpr toFactor)
open L128.Balance.Gram (MatrixBlock)

def signed (x : ℕ) : ℤ := if x % 2 == 0 then Int.ofNat (x/2) else Int.negSucc (x/2)

def restoreTile (t : ℕ) : Tile := ⟨t%2==1,(t/2)%64,t/128⟩
def restoreLane (keys back : Array ℕ) : Lane := ⟨keys.map restoreTile,back⟩

def restoreBand (n m : ℕ) (u v : Array ℕ) : Band :=
  let a:=fun j=>u.getD j 0
  let c:=fun j=>signed (v.getD j 0)
  let cell:=fun j=>Cell.mk (c j) (c (j+1)) (c (j+2)) (c (j+3))
  let p:=fun i j=>a (4+10*i+j)
  let row:=fun i=>Policy.mk
    ⟨p i 0,p i 1,signed (p i 2),signed (p i 3),signed (p i 4),signed (p i 5)⟩
    ((Array.range m).map fun j=>cell (4*(i*m+j)))
    (signed (p i 6)) (p i 7) ⟨p i 8,p i 9⟩
  ⟨⟨a 0,a 1⟩,⟨a 2,a 3⟩,(List.range n).map row⟩

elab "densityGramData% " f:str : term => do
  let b ← IO.FS.readBinFile f.getString
  unless b.size ≥ 6 do throwError "Incomplete Gram data"
  let n := wordAt b 0 2 3
  let root := wordAt b 2 2 3
  let labels := wordAt b 4 2 3
  unless b.size == 6+labels+22*n*n do throwError "Incorrect matrix length"
  let ints (i s : Nat) := mkApp (Lean.mkConst ``toFactor) (wordExpr b i (n*n) s 128)
  return mkApp5 (Lean.mkConst ``MatrixBlock.mk) (mkRawNatLit n) (mkRawNatLit root)
    (wordExpr b 6 labels 1 32) (ints (6+labels) 16) (ints (6+labels+16*n*n) 6)

elab "densitySealData% " f:str : term => do
  let b ← IO.FS.readBinFile f.getString
  unless b.size ≥ 14 do throwError "Incomplete charge data"
  let root:=wordAt b 0 2 3
  let n:=wordAt b 2 2 3
  let m:=wordAt b 4 2 3
  let a:=wordAt b 6 2 3
  let r:=wordAt b 8 2 3
  let c:=wordAt b 10 2 3
  let s:=wordAt b 12 2 3
  let u:=14
  let v:=u+(4+10*n)*24
  let i:=v+4*m*n*4
  let j:=i+(a+r)*2
  let k:=j+(c+s)*2
  unless b.size == k+a*c*16 do throwError "Incorrect charge data length"
  let band:=mkApp4 (Lean.mkConst ``restoreBand) (mkRawNatLit n) (mkRawNatLit m)
    (wordExpr b u (4+10*n) 24 64) (wordExpr b v (4*m*n) 4 256)
  let lane (i a r : Nat) :=mkApp2 (Lean.mkConst ``restoreLane)
    (wordExpr b i a 2 128) (wordExpr b (i+2*a) r 2 128)
  let cells:=mkApp (Lean.mkConst ``toFactor) (wordExpr b k (a*c) 16 128)
  return mkApp5 (Lean.mkConst ``Seal.mk) (mkRawNatLit root) band
    (lane i a r) (lane j c s) cells

end L128.Density
