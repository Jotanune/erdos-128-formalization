import Projection.Linked.ten8a
import Projection.Grids.ok_mat_ten8a
import Projection.ProvedE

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
theorem paid_ten8a [Fintype V] (tf : TriangleFree G) (hw : Normalized w) :
    0 ≤ expect tf w level10 (fun i=>(host_ten8a i:ℝ)) :=
  SquareCard.positive (c:=card_ten8a) ok_mat_ten8a provedE linked_ten8a tf hw level10
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.paid_ten8a
