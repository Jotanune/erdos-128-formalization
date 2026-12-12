import Projection.Directory.rowC00000
import Projection.Directory.rowC01097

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
theorem labelsC : bookC.Audited partyC 0 bookC.keys.size := by
  rw [bookC_size]
  exact (Directory.Audited.append rowC00000 rowC01097)
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.labelsC
