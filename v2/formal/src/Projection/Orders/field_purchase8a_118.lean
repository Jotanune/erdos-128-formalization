import Projection.Orders.purchase8a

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
theorem field_purchase8a_118 : sale_purchase8a.Sound 8 ⟨295000,295000⟩ 118 214 :=
  Hinge.Market.checked (by native_decide)
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.field_purchase8a_118
