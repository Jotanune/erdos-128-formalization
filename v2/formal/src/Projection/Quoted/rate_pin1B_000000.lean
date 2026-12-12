import Projection.Quoted.pin1B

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
theorem rate_pin1B_000000 : chartB.Rates card_pin1B.charge cells_pin1B 0 42083 :=
  Schedule.sparsed card_pin1B.quiet (by native_decide)
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.rate_pin1B_000000
