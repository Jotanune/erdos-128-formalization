import Projection.Letters.b
import Projection.Quoted.mix5b0
import Projection.Quoted.mix5b1
import Projection.Quoted.mix5b2
import Projection.Quoted.mix7b0
import Projection.Quoted.mix7b1
import Projection.Quoted.mix7b2
import Projection.Quoted.purchase7b0
import Projection.Quoted.purchase7b1
import Projection.Quoted.purchase7b2
import Projection.Quoted.ticketb0
import Projection.Quoted.ticketb1
import Projection.Quoted.ticketb2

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
theorem priced_b : Nine.check letter_b
    (Nine.plus (panelBlend host_mix5b0 host_mix5b1 host_mix5b2) (panelBlend host_mix7b0 host_mix7b1 host_mix7b2))
    (Nine.plus (panelBlend host_purchase7b0 host_purchase7b1 host_purchase7b2) (panelBlend host_ticketb0 host_ticketb1 host_ticketb2)) = true := by native_decide
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.priced_b
