import Projection.Orders.field_purchase8b_000
import Projection.Orders.field_purchase8b_068
import Projection.Orders.field_purchase8b_113
import Projection.Orders.field_purchase8b_185
import Projection.Orders.field_purchase8b_239
import Projection.Orders.field_purchase8b_264
import Projection.Orders.field_purchase8b_294
import Projection.Orders.field_purchase8b_314
import Projection.Orders.field_purchase8b_349
import Projection.Orders.field_purchase8b_384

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
theorem sold_purchase8b : sale_purchase8b.Sound 8 ⟨319700,319700⟩ 0 sale_purchase8b.terms.size := by
  rw [capacity_purchase8b]
  exact (Hinge.Market.Sound.append (Hinge.Market.Sound.append (Hinge.Market.Sound.append field_purchase8b_000 field_purchase8b_068) (Hinge.Market.Sound.append field_purchase8b_113 (Hinge.Market.Sound.append field_purchase8b_185 field_purchase8b_239))) (Hinge.Market.Sound.append (Hinge.Market.Sound.append field_purchase8b_264 field_purchase8b_294) (Hinge.Market.Sound.append field_purchase8b_314 (Hinge.Market.Sound.append field_purchase8b_349 field_purchase8b_384))))
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.sold_purchase8b
