import Projection.Quoted.rate_flat0A_000000
import Projection.Quoted.post_flat0A_00000
import Projection.Quoted.post_flat0A_01428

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
theorem linked_flat0A : chartA.Linked card_flat0A.charge host_flat0A := by
  refine ⟨cells_flat0A,?_,?_⟩
  · rw [slotsA]
    exact rate_flat0A_000000
  · rw [hostsA]
    exact (Schedule.Posted.append post_flat0A_00000 post_flat0A_01428)
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.linked_flat0A
