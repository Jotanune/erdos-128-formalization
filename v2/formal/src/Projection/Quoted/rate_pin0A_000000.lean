import Projection.Quoted.pin0A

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
theorem rate_pin0A_000000 : chartA.Rates card_pin0A.charge cells_pin0A 0 1225 :=
  Schedule.sparsed card_pin0A.quiet (by native_decide)
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.rate_pin0A_000000
