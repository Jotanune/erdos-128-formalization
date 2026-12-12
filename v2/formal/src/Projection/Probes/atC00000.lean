import Projection.PaperC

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
theorem atC00000 : placedC 0 40 :=
  seen (show checkSeatsC 0 40 (bundleData% "data/projection/seats/atC00000.bin" 2 30240)=true by native_decide)
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.atC00000
