import Projection.Quoted.mix5c1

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
theorem rate_mix5c1_103832 : chartC.Rates (Hinge.collect mix5c.total 1) cells_mix5c1 103832 145870 :=
  Schedule.sparsed (mix5c.quiet 1) (by native_decide)
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.rate_mix5c1_103832
