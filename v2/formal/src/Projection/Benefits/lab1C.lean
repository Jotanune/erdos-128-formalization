import Projection.Linked.lab1C
import Projection.Grids.ok_mat_lab1C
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
theorem paid_lab1C [Fintype V] (tf : TriangleFree G) (hw : Normalized w) :
    0 ≤ expect tf w level9 (fun i=>(host_lab1C i:ℝ)) :=
  SquareCard.positive (c:=card_lab1C) ok_mat_lab1C provedC linked_lab1C tf hw level9
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.paid_lab1C
