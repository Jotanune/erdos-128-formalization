import Projection.Quoted.rate_purchase8a0_000000
import Projection.Quoted.rate_purchase8a0_095471
import Projection.Quoted.rate_purchase8a0_226068
import Projection.Quoted.rate_purchase8a0_373856
import Projection.Quoted.rate_purchase8a0_518403
import Projection.Quoted.rate_purchase8a0_670090
import Projection.Quoted.post_purchase8a0_00000
import Projection.Quoted.post_purchase8a0_10000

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
theorem linked_purchase8a0 : chartE.Linked (Hinge.collect sale_purchase8a.total 0) host_purchase8a0 := by
  refine ⟨cells_purchase8a0,?_,?_⟩
  · rw [slotsE]
    exact (Schedule.Rates.append (Schedule.Rates.append rate_purchase8a0_000000 (Schedule.Rates.append rate_purchase8a0_095471 rate_purchase8a0_226068)) (Schedule.Rates.append rate_purchase8a0_373856 (Schedule.Rates.append rate_purchase8a0_518403 rate_purchase8a0_670090)))
  · rw [hostsE]
    exact (Schedule.Posted.append post_purchase8a0_00000 post_purchase8a0_10000)
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.linked_purchase8a0
