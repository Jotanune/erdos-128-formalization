import Projection.Quoted.rate_purchase8b0_000000
import Projection.Quoted.rate_purchase8b0_128337
import Projection.Quoted.rate_purchase8b0_287266
import Projection.Quoted.rate_purchase8b0_417044
import Projection.Quoted.rate_purchase8b0_546268
import Projection.Quoted.rate_purchase8b0_695181
import Projection.Quoted.post_purchase8b0_00000
import Projection.Quoted.post_purchase8b0_10000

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
theorem linked_purchase8b0 : chartE.Linked (Hinge.collect sale_purchase8b.total 0) host_purchase8b0 := by
  refine ⟨cells_purchase8b0,?_,?_⟩
  · rw [slotsE]
    exact (Schedule.Rates.append (Schedule.Rates.append rate_purchase8b0_000000 (Schedule.Rates.append rate_purchase8b0_128337 rate_purchase8b0_287266)) (Schedule.Rates.append rate_purchase8b0_417044 (Schedule.Rates.append rate_purchase8b0_546268 rate_purchase8b0_695181)))
  · rw [hostsE]
    exact (Schedule.Posted.append post_purchase8b0_00000 post_purchase8b0_10000)
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.linked_purchase8b0
