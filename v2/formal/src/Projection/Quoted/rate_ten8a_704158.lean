import Projection.Quoted.ten8a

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
theorem rate_ten8a_704158 : chartE.Rates card_ten8a.charge cells_ten8a 704158 724790 :=
  Schedule.sparsed card_ten8a.quiet (by native_decide)
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.rate_ten8a_704158
