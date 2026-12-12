import Projection.Quoted.mix5e1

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
theorem rate_mix5e1_145870 : chartC.Rates (Hinge.collect mix5e.total 1) cells_mix5e1 145870 148237 :=
  Schedule.sparsed (mix5e.quiet 1) (by native_decide)
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.rate_mix5e1_145870
