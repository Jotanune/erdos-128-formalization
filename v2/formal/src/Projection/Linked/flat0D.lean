import Projection.Quoted.rate_flat0D_000000
import Projection.Quoted.post_flat0D_00000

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
theorem linked_flat0D : chartD.Linked card_flat0D.charge host_flat0D := by
  refine ⟨cells_flat0D,?_,?_⟩
  · rw [slotsD]
    exact rate_flat0D_000000
  · rw [hostsD]
    exact post_flat0D_00000
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.linked_flat0D
