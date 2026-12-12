import Projection.Orders.field_purchase7b_000
import Projection.Orders.field_purchase7b_010
import Projection.Orders.field_purchase7b_016
import Projection.Orders.field_purchase7b_031
import Projection.Orders.field_purchase7b_055
import Projection.Orders.field_purchase7b_061
import Projection.Orders.field_purchase7b_069
import Projection.Orders.field_purchase7b_081
import Projection.Orders.field_purchase7b_096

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
theorem sold_purchase7b : sale_purchase7b.Sound 7 ⟨295000,319700⟩ 0 sale_purchase7b.terms.size := by
  rw [capacity_purchase7b]
  exact (Hinge.Market.Sound.append (Hinge.Market.Sound.append (Hinge.Market.Sound.append field_purchase7b_000 field_purchase7b_010) (Hinge.Market.Sound.append field_purchase7b_016 field_purchase7b_031)) (Hinge.Market.Sound.append (Hinge.Market.Sound.append field_purchase7b_055 field_purchase7b_061) (Hinge.Market.Sound.append field_purchase7b_069 (Hinge.Market.Sound.append field_purchase7b_081 field_purchase7b_096))))
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.sold_purchase7b
