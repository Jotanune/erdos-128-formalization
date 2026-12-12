import Projection.Quoted.rate_mix5c0_000000
import Projection.Quoted.rate_mix5c0_049804
import Projection.Quoted.rate_mix5c0_103832
import Projection.Quoted.rate_mix5c0_145870
import Projection.Quoted.post_mix5c0_00000
import Projection.Quoted.post_mix5c0_01190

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
theorem linked_mix5c0 : chartC.Linked (Hinge.collect mix5c.total 0) host_mix5c0 := by
  refine ⟨cells_mix5c0,?_,?_⟩
  · rw [slotsC]
    exact (Schedule.Rates.append (Schedule.Rates.append rate_mix5c0_000000 rate_mix5c0_049804) (Schedule.Rates.append rate_mix5c0_103832 rate_mix5c0_145870))
  · rw [hostsC]
    exact (Schedule.Posted.append post_mix5c0_00000 post_mix5c0_01190)
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.linked_mix5c0
