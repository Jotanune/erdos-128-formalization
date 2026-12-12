import Projection.Quoted.rate_lab0C_000000
import Projection.Quoted.rate_lab0C_042074
import Projection.Quoted.rate_lab0C_091936
import Projection.Quoted.rate_lab0C_130673
import Projection.Quoted.post_lab0C_00000
import Projection.Quoted.post_lab0C_01190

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
theorem linked_lab0C : chartC.Linked card_lab0C.charge host_lab0C := by
  refine ⟨cells_lab0C,?_,?_⟩
  · rw [slotsC]
    exact (Schedule.Rates.append (Schedule.Rates.append rate_lab0C_000000 rate_lab0C_042074) (Schedule.Rates.append rate_lab0C_091936 rate_lab0C_130673))
  · rw [hostsC]
    exact (Schedule.Posted.append post_lab0C_00000 post_lab0C_01190)
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.linked_lab0C
