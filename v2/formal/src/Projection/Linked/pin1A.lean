import Projection.Quoted.rate_pin1A_000000
import Projection.Quoted.post_pin1A_00000
import Projection.Quoted.post_pin1A_01428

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
theorem linked_pin1A : chartA.Linked card_pin1A.charge host_pin1A := by
  refine ⟨cells_pin1A,?_,?_⟩
  · rw [slotsA]
    exact rate_pin1A_000000
  · rw [hostsA]
    exact (Schedule.Posted.append post_pin1A_00000 post_pin1A_01428)
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.linked_pin1A
