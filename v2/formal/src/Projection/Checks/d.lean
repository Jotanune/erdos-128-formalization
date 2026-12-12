import Projection.Letters.d
import Projection.Quoted.mix5d0
import Projection.Quoted.mix5d1
import Projection.Quoted.mix5d2
import Projection.Quoted.mix7d0
import Projection.Quoted.mix7d1
import Projection.Quoted.mix7d2
import Projection.Quoted.purchase7d0
import Projection.Quoted.purchase7d1
import Projection.Quoted.purchase7d2
import Projection.Quoted.ticketd0
import Projection.Quoted.ticketd1
import Projection.Quoted.ticketd2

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
theorem priced_d : Nine.check letter_d
    (Nine.plus (panelBlend host_mix5d0 host_mix5d1 host_mix5d2) (panelBlend host_mix7d0 host_mix7d1 host_mix7d2))
    (Nine.plus (panelBlend host_purchase7d0 host_purchase7d1 host_purchase7d2) (panelBlend host_ticketd0 host_ticketd1 host_ticketd2)) = true := by native_decide
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.priced_d
