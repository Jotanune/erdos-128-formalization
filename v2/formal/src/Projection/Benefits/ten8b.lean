import Projection.Linked.ten8b
import Projection.Grids.ok_mat_ten8b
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
theorem paid_ten8b [Fintype V] (tf : TriangleFree G) (hw : Normalized w) :
    0 ≤ expect tf w level10 (fun i=>(host_ten8b i:ℝ)) :=
  SquareCard.positive (c:=card_ten8b) ok_mat_ten8b provedE linked_ten8b tf hw level10
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.paid_ten8b
