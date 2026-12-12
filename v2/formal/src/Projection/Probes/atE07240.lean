import Projection.PaperE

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
theorem atE07240 : placedE 7240 7740 :=
  seen (show checkSeatsE 7240 7740 (bundleData% "data/projection/seats/atE07240.bin" 2 45000)=true by native_decide)
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.atE07240
