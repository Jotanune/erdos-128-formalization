import Projection.Orders.field_purchase7c_000
import Projection.Orders.field_purchase7c_013
import Projection.Orders.field_purchase7c_025
import Projection.Orders.field_purchase7c_049
import Projection.Orders.field_purchase7c_056
import Projection.Orders.field_purchase7c_067
import Projection.Orders.field_purchase7c_072
import Projection.Orders.field_purchase7c_083
import Projection.Orders.field_purchase7c_091
import Projection.Orders.field_purchase7c_105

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
theorem sold_purchase7c : sale_purchase7c.Sound 7 ⟨295000,319700⟩ 0 sale_purchase7c.terms.size := by
  rw [capacity_purchase7c]
  exact (Hinge.Market.Sound.append (Hinge.Market.Sound.append (Hinge.Market.Sound.append field_purchase7c_000 field_purchase7c_013) (Hinge.Market.Sound.append field_purchase7c_025 (Hinge.Market.Sound.append field_purchase7c_049 field_purchase7c_056))) (Hinge.Market.Sound.append (Hinge.Market.Sound.append field_purchase7c_067 field_purchase7c_072) (Hinge.Market.Sound.append field_purchase7c_083 (Hinge.Market.Sound.append field_purchase7c_091 field_purchase7c_105))))
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.sold_purchase7c
