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
theorem atE11740 : placedE 11740 12172 :=
  seen (show checkSeatsE 11740 12172 (bundleData% "data/projection/seats/atE11740.bin" 2 38880)=true by native_decide)
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.atE11740
