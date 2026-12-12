import Projection.Quoted.rate_pin0B_000000
import Projection.Quoted.post_pin0B_00000
import Projection.Quoted.post_pin0B_00535
import Projection.Quoted.post_pin0B_01070
import Projection.Quoted.post_pin0B_01605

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
theorem linked_pin0B : chartB.Linked card_pin0B.charge host_pin0B := by
  refine ⟨cells_pin0B,?_,?_⟩
  · rw [slotsB]
    exact rate_pin0B_000000
  · rw [hostsB]
    exact (Schedule.Posted.append (Schedule.Posted.append post_pin0B_00000 post_pin0B_00535) (Schedule.Posted.append post_pin0B_01070 post_pin0B_01605))
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.linked_pin0B
