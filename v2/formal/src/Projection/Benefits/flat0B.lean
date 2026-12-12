import Projection.Linked.flat0B
import Projection.Grids.ok_mat_flat0B
import Projection.ProvedB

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
theorem paid_flat0B [Fintype V] (tf : TriangleFree G) (hw : Normalized w) :
    0 ≤ expect tf w level9 (fun i=>(host_flat0B i:ℝ)) :=
  SquareCard.positive (c:=card_flat0B) ok_mat_flat0B provedB linked_flat0B tf hw level9
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.paid_flat0B
