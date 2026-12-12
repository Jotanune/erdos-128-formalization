import Projection.Quoted.rate_hinge0A_000000
import Projection.Quoted.post_hinge0A_00000
import Projection.Quoted.post_hinge0A_01428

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
theorem linked_hinge0A : chartA.Linked card_hinge0A.charge host_hinge0A := by
  refine ⟨cells_hinge0A,?_,?_⟩
  · rw [slotsA]
    exact rate_hinge0A_000000
  · rw [hostsA]
    exact (Schedule.Posted.append post_hinge0A_00000 post_hinge0A_01428)
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.linked_hinge0A
