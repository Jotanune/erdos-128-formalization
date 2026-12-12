import Projection.Orders.field_purchase8a_000
import Projection.Orders.field_purchase8a_058
import Projection.Orders.field_purchase8a_118
import Projection.Orders.field_purchase8a_214
import Projection.Orders.field_purchase8a_250
import Projection.Orders.field_purchase8a_275
import Projection.Orders.field_purchase8a_308
import Projection.Orders.field_purchase8a_378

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
theorem sold_purchase8a : sale_purchase8a.Sound 8 ⟨295000,295000⟩ 0 sale_purchase8a.terms.size := by
  rw [capacity_purchase8a]
  exact (Hinge.Market.Sound.append (Hinge.Market.Sound.append (Hinge.Market.Sound.append field_purchase8a_000 field_purchase8a_058) (Hinge.Market.Sound.append field_purchase8a_118 field_purchase8a_214)) (Hinge.Market.Sound.append (Hinge.Market.Sound.append field_purchase8a_250 field_purchase8a_275) (Hinge.Market.Sound.append field_purchase8a_308 field_purchase8a_378)))
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.sold_purchase8a
