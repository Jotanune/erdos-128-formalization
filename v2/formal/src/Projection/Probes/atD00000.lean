import Projection.PaperD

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
theorem atD00000 : placedD 0 360 :=
  seen (show checkSeatsD 0 360 (bundleData% "data/projection/seats/atD00000.bin" 2 25920)=true by native_decide)
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.atD00000
