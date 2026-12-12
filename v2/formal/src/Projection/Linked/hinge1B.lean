import Projection.Quoted.rate_hinge1B_000000
import Projection.Quoted.post_hinge1B_00000
import Projection.Quoted.post_hinge1B_00535
import Projection.Quoted.post_hinge1B_01070
import Projection.Quoted.post_hinge1B_01605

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
theorem linked_hinge1B : chartB.Linked card_hinge1B.charge host_hinge1B := by
  refine ⟨cells_hinge1B,?_,?_⟩
  · rw [slotsB]
    exact rate_hinge1B_000000
  · rw [hostsB]
    exact (Schedule.Posted.append (Schedule.Posted.append post_hinge1B_00000 post_hinge1B_00535) (Schedule.Posted.append post_hinge1B_01070 post_hinge1B_01605))
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.linked_hinge1B
