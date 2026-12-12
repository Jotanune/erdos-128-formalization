import Projection.Orders.field_purchase7d_000
import Projection.Orders.field_purchase7d_014
import Projection.Orders.field_purchase7d_025
import Projection.Orders.field_purchase7d_050
import Projection.Orders.field_purchase7d_057
import Projection.Orders.field_purchase7d_067
import Projection.Orders.field_purchase7d_072
import Projection.Orders.field_purchase7d_082
import Projection.Orders.field_purchase7d_091
import Projection.Orders.field_purchase7d_105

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
theorem sold_purchase7d : sale_purchase7d.Sound 7 ⟨295000,319700⟩ 0 sale_purchase7d.terms.size := by
  rw [capacity_purchase7d]
  exact (Hinge.Market.Sound.append (Hinge.Market.Sound.append (Hinge.Market.Sound.append field_purchase7d_000 field_purchase7d_014) (Hinge.Market.Sound.append field_purchase7d_025 (Hinge.Market.Sound.append field_purchase7d_050 field_purchase7d_057))) (Hinge.Market.Sound.append (Hinge.Market.Sound.append field_purchase7d_067 field_purchase7d_072) (Hinge.Market.Sound.append field_purchase7d_082 (Hinge.Market.Sound.append field_purchase7d_091 field_purchase7d_105))))
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.sold_purchase7d
