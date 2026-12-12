import Projection.Quoted.rate_pin0C_000000
import Projection.Quoted.rate_pin0C_042074
import Projection.Quoted.rate_pin0C_091936
import Projection.Quoted.rate_pin0C_130673
import Projection.Quoted.post_pin0C_00000
import Projection.Quoted.post_pin0C_01190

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
theorem linked_pin0C : chartC.Linked card_pin0C.charge host_pin0C := by
  refine ⟨cells_pin0C,?_,?_⟩
  · rw [slotsC]
    exact (Schedule.Rates.append (Schedule.Rates.append rate_pin0C_000000 rate_pin0C_042074) (Schedule.Rates.append rate_pin0C_091936 rate_pin0C_130673))
  · rw [hostsC]
    exact (Schedule.Posted.append post_pin0C_00000 post_pin0C_01190)
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.linked_pin0C
