import Projection.Linked.pin0C
import Projection.Grids.ok_mat_pin0C
import Projection.ProvedC

namespace L128.Bound23.Price.Projection
open Erdos128 Host Host.Plain Flags
open scoped Classical
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 262144
universe u
variable {V : Type u} {G : SimpleGraph V} {w : V → ℝ}

set_option Elab.async false
theorem paid_pin0C [Fintype V] (tf : TriangleFree G) (hw : Normalized w) :
    0 ≤ expect tf w level9 (fun i=>(host_pin0C i:ℝ)) :=
  SquareCard.positive (c:=card_pin0C) ok_mat_pin0C provedC linked_pin0C tf hw level9
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.paid_pin0C
