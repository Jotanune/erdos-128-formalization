import Projection.Wide
import Bound23.TermReader

namespace L128.Bound23.Price.Projection
open Erdos128 Host Host.Plain Flags
open scoped Classical
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
universe u
variable {V : Type u} {G : SimpleGraph V} {w : V → ℝ}


/-- The only elaboration operation is to inject blocks of literal natural
numbers. The packing and all relational checks are ordinary Lean terms. -/
def regroup (width step count : ℕ) (words : List ℕ) : Array ℕ :=
  ((words.flatMap fun x=>(List.range step).map fun i=>
    (x >>> (width*i))%(2^width)).take count).toArray

open Lean Elab Term L128.Fiber.Reader L128.Bound23.Lanes in
elab "bundleData% " f:str width:num count:num : term => do
  let bytes ← IO.FS.readBinFile f.getString
  let size := count.getNat
  let span := width.getNat
  unless bytes.size == size*span do throwError "Incomplete fixed-size table"
  let step := max 1 (2048/span)
  let stride := span*step
  let mut pieces := #[]
  for j in [:(bytes.size+stride-1)/stride] do
    let x := wordAt bytes (j*stride) (min stride (bytes.size-j*stride)) 18
    pieces := pieces.push (mkRawNatLit x)
  return mkApp4 (mkConst ``regroup) (mkRawNatLit (8*span)) (mkRawNatLit step)
    (mkRawNatLit size) (listOf ``Nat pieces)

end
end L128.Bound23.Price.Projection
