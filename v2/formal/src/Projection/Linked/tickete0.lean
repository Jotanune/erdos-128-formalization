import Projection.Quoted.rate_tickete0_000000
import Projection.Quoted.rate_tickete0_057707
import Projection.Quoted.rate_tickete0_113512
import Projection.Quoted.post_tickete0_00000
import Projection.Quoted.post_tickete0_01190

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
theorem linked_tickete0 : chartC.Linked (Hinge.collect tickete 0) host_tickete0 := by
  refine ⟨cells_tickete0,?_,?_⟩
  · rw [slotsC]
    exact (Schedule.Rates.append rate_tickete0_000000 (Schedule.Rates.append rate_tickete0_057707 rate_tickete0_113512))
  · rw [hostsC]
    exact (Schedule.Posted.append post_tickete0_00000 post_tickete0_01190)
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.linked_tickete0
