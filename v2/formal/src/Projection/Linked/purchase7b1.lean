import Projection.Quoted.rate_purchase7b1_000000
import Projection.Quoted.post_purchase7b1_00000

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
theorem linked_purchase7b1 : chartD.Linked (Hinge.collect sale_purchase7b.total 1) host_purchase7b1 := by
  refine ⟨cells_purchase7b1,?_,?_⟩
  · rw [slotsD]
    exact rate_purchase7b1_000000
  · rw [hostsD]
    exact post_purchase7b1_00000
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.linked_purchase7b1
