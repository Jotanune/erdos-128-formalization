import Projection.Letters.e
import Projection.Quoted.mix5e0
import Projection.Quoted.mix5e1
import Projection.Quoted.mix5e2
import Projection.Quoted.mix7e0
import Projection.Quoted.mix7e1
import Projection.Quoted.mix7e2
import Projection.Quoted.purchase7e0
import Projection.Quoted.purchase7e1
import Projection.Quoted.purchase7e2
import Projection.Quoted.tickete0
import Projection.Quoted.tickete1
import Projection.Quoted.tickete2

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
theorem priced_e : Nine.check letter_e
    (Nine.plus (panelBlend host_mix5e0 host_mix5e1 host_mix5e2) (panelBlend host_mix7e0 host_mix7e1 host_mix7e2))
    (Nine.plus (panelBlend host_purchase7e0 host_purchase7e1 host_purchase7e2) (panelBlend host_tickete0 host_tickete1 host_tickete2)) = true := by native_decide
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.priced_e
