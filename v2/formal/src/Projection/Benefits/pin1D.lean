import Projection.Linked.pin1D
import Projection.Grids.ok_mat_pin1D
import Projection.ProvedD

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
theorem paid_pin1D [Fintype V] (tf : TriangleFree G) (hw : Normalized w) :
    0 ≤ expect tf w level9 (fun i=>(host_pin1D i:ℝ)) :=
  SquareCard.positive (c:=card_pin1D) ok_mat_pin1D settledD linked_pin1D tf hw level9
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.paid_pin1D
