import Projection.Quoted.rate_mix7e2_000000
import Projection.Quoted.rate_mix7e2_077622
import Projection.Quoted.post_mix7e2_00000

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
theorem linked_mix7e2 : chartD.Linked (Hinge.collect mix7e.total 2) host_mix7e2 := by
  refine ⟨cells_mix7e2,?_,?_⟩
  · rw [slotsD]
    exact (Schedule.Rates.append rate_mix7e2_000000 rate_mix7e2_077622)
  · rw [hostsD]
    exact post_mix7e2_00000
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.linked_mix7e2
