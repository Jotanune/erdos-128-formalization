import Projection.Quoted.purchase7d2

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
theorem rate_purchase7d2_000000 : chartD.Rates (Hinge.collect sale_purchase7d.total 2) cells_purchase7d2 0 78146 :=
  Schedule.sparsed (sale_purchase7d.quiet 2) (by native_decide)
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.rate_purchase7d2_000000
