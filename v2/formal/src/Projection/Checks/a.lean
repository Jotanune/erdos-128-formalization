import Projection.Letters.a
import Projection.Quoted.mix5a0
import Projection.Quoted.mix5a1
import Projection.Quoted.mix5a2
import Projection.Quoted.mix7a0
import Projection.Quoted.mix7a1
import Projection.Quoted.mix7a2
import Projection.Quoted.purchase7a0
import Projection.Quoted.purchase7a1
import Projection.Quoted.purchase7a2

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
theorem priced_a : Nine.check letter_a
    (Nine.plus (panelBlend host_mix5a0 host_mix5a1 host_mix5a2) (panelBlend host_mix7a0 host_mix7a1 host_mix7a2))
    (panelBlend host_purchase7a0 host_purchase7a1 host_purchase7a2) = true := by native_decide
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.priced_a
