import Projection.Quoted.rate_ticketd1_000000
import Projection.Quoted.rate_ticketd1_032661
import Projection.Quoted.rate_ticketd1_070958
import Projection.Quoted.rate_ticketd1_109097
import Projection.Quoted.post_ticketd1_00000
import Projection.Quoted.post_ticketd1_01190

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
theorem linked_ticketd1 : chartC.Linked (Hinge.collect ticketd 1) host_ticketd1 := by
  refine ⟨cells_ticketd1,?_,?_⟩
  · rw [slotsC]
    exact (Schedule.Rates.append (Schedule.Rates.append rate_ticketd1_000000 rate_ticketd1_032661) (Schedule.Rates.append rate_ticketd1_070958 rate_ticketd1_109097))
  · rw [hostsC]
    exact (Schedule.Posted.append post_ticketd1_00000 post_ticketd1_01190)
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.linked_ticketd1
