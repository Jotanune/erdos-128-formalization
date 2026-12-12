import Projection.Check5.small_2_0000
import Projection.Check5.small_2_0096
import Projection.Check5.small_2_1000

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
theorem replay2 : row_five_2.supported 0 1897 :=
  (Small.supported.join small_2_0000 (Small.supported.join small_2_0096 small_2_1000))
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.replay2
