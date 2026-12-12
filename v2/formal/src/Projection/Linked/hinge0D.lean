import Projection.Quoted.rate_hinge0D_000000
import Projection.Quoted.post_hinge0D_00000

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
theorem linked_hinge0D : chartD.Linked card_hinge0D.charge host_hinge0D := by
  refine ⟨cells_hinge0D,?_,?_⟩
  · rw [slotsD]
    exact rate_hinge0D_000000
  · rw [hostsD]
    exact post_hinge0D_00000
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.linked_hinge0D
