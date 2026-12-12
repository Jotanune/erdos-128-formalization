import Projection.Probes.atD00000
import Projection.Probes.atD00360
import Projection.Probes.atD01200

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
theorem screenedD : placedD 0 h9.size := by
  rw [size9]
  exact (Confirmed.append atD00000 (Confirmed.append atD00360 atD01200))
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.screenedD
