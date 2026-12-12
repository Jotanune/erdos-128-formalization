import Projection.ChartB
import Projection.ScreenB
import Projection.LabelsB
import Projection.Ready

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
theorem provedB : chartB.Checked :=
  ready partyB bookB h9 frame333 seatsB shapesB lawfulB design333
    rotatedB screenedB labelsB facesB
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.provedB
