import Projection.Grids.row_five_2
import Projection.Trace5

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
theorem small_2_1000 : row_five_2.supported 1000 1897 := small_test (by native_decide)
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.small_2_1000
