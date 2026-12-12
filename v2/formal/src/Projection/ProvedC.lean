import Projection.ChartC
import Projection.ScreenC
import Projection.LabelsC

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
theorem provedC : chartC.Checked :=
  ⟨lawfulC,design522,rotatedC,screenedC,labelsC,facesC⟩
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.provedC
