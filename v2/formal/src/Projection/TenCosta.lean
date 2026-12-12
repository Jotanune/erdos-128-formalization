import Projection.TenData
import Projection.Revenue
import Projection.Pair4
import Projection.Pair6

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
theorem direct_a : tenTest line_a
    (integerAt totals4a) (integerAt totals6a) (integerAt gram8a) (integerAt buya)=true := by
  native_decide
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.direct_a
