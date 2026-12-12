import Projection.Quoted.mix7b0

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
theorem rate_mix7b0_058088 : chartD.Rates (Hinge.collect mix7b.total 0) cells_mix7b0 58088 78146 :=
  Schedule.sparsed (mix7b.quiet 0) (by native_decide)
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.rate_mix7b0_058088
