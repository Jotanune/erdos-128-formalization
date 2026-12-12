import Projection.Quoted.hinge0D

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
theorem rate_hinge0D_000000 : chartD.Rates card_hinge0D.charge cells_hinge0D 0 78146 :=
  Schedule.sparsed card_hinge0D.quiet (by native_decide)
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.rate_hinge0D_000000
