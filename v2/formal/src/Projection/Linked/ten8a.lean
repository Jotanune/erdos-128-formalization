import Projection.Quoted.rate_ten8a_000000
import Projection.Quoted.rate_ten8a_110000
import Projection.Quoted.rate_ten8a_401021
import Projection.Quoted.rate_ten8a_704158
import Projection.Quoted.post_ten8a_00000
import Projection.Quoted.post_ten8a_10000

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
theorem linked_ten8a : chartE.Linked card_ten8a.charge host_ten8a := by
  refine ⟨cells_ten8a,?_,?_⟩
  · rw [slotsE]
    exact (Schedule.Rates.append (Schedule.Rates.append rate_ten8a_000000 rate_ten8a_110000) (Schedule.Rates.append rate_ten8a_401021 rate_ten8a_704158))
  · rw [hostsE]
    exact (Schedule.Posted.append post_ten8a_00000 post_ten8a_10000)
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.linked_ten8a
