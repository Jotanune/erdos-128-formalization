import Projection.Quoted.rate_pin2D_000000
import Projection.Quoted.post_pin2D_00000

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
theorem linked_pin2D : chartD.Linked card_pin2D.charge host_pin2D := by
  refine ⟨cells_pin2D,?_,?_⟩
  · rw [slotsD]
    exact rate_pin2D_000000
  · rw [hostsD]
    exact post_pin2D_00000
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.linked_pin2D
