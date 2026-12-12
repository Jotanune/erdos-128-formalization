import Projection.PaperA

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
theorem atA00296 : placedA 296 420 :=
  seen (show checkSeatsA 296 420 (bundleData% "data/projection/seats/atA00296.bin" 2 78120)=true by native_decide)
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.atA00296
