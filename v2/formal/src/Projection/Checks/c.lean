import Projection.Letters.c
import Projection.Quoted.mix5c0
import Projection.Quoted.mix5c1
import Projection.Quoted.mix5c2
import Projection.Quoted.mix7c0
import Projection.Quoted.mix7c1
import Projection.Quoted.mix7c2
import Projection.Quoted.purchase7c0
import Projection.Quoted.purchase7c1
import Projection.Quoted.purchase7c2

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
theorem priced_c : Nine.check letter_c
    (Nine.plus (panelBlend host_mix5c0 host_mix5c1 host_mix5c2) (panelBlend host_mix7c0 host_mix7c1 host_mix7c2))
    (panelBlend host_purchase7c0 host_purchase7c1 host_purchase7c2) = true := by native_decide
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.priced_c
