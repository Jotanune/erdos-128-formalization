import Projection.Quoted.rate_tickete1_000000
import Projection.Quoted.rate_tickete1_057707
import Projection.Quoted.rate_tickete1_113512
import Projection.Quoted.post_tickete1_00000
import Projection.Quoted.post_tickete1_01190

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
theorem linked_tickete1 : chartC.Linked (Hinge.collect tickete 1) host_tickete1 := by
  refine ⟨cells_tickete1,?_,?_⟩
  · rw [slotsC]
    exact (Schedule.Rates.append rate_tickete1_000000 (Schedule.Rates.append rate_tickete1_057707 rate_tickete1_113512))
  · rw [hostsC]
    exact (Schedule.Posted.append post_tickete1_00000 post_tickete1_01190)
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.linked_tickete1
