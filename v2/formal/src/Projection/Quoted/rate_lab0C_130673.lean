import Projection.Quoted.lab0C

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
theorem rate_lab0C_130673 : chartC.Rates card_lab0C.charge cells_lab0C 130673 148237 :=
  Schedule.sparsed card_lab0C.quiet (by native_decide)
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.rate_lab0C_130673
