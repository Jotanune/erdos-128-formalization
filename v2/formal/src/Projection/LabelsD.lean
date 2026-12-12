import Projection.Directory.rowD00000
import Projection.Directory.rowD00031
import Projection.Directory.rowD00062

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
theorem labelsD : bookD.Audited partyD 0 bookD.keys.size := by
  rw [bookD_size]
  exact (Directory.Audited.append rowD00000 (Directory.Audited.append rowD00031 rowD00062))
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.labelsD
