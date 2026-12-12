import Projection.Quoted.rate_ticketb1_000000
import Projection.Quoted.rate_ticketb1_064827
import Projection.Quoted.rate_ticketb1_132719
import Projection.Quoted.post_ticketb1_00000
import Projection.Quoted.post_ticketb1_01190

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
theorem linked_ticketb1 : chartC.Linked (Hinge.collect ticketb 1) host_ticketb1 := by
  refine ⟨cells_ticketb1,?_,?_⟩
  · rw [slotsC]
    exact (Schedule.Rates.append rate_ticketb1_000000 (Schedule.Rates.append rate_ticketb1_064827 rate_ticketb1_132719))
  · rw [hostsC]
    exact (Schedule.Posted.append post_ticketb1_00000 post_ticketb1_01190)
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.linked_ticketb1
