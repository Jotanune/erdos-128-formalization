import Projection.Quoted.purchase7e1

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
theorem rate_purchase7e1_000000 : chartD.Rates (Hinge.collect sale_purchase7e.total 1) cells_purchase7e1 0 78146 :=
  Schedule.sparsed (sale_purchase7e.quiet 1) (by native_decide)
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.rate_purchase7e1_000000
