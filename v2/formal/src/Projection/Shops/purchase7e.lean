import Projection.Orders.field_purchase7e_000
import Projection.Orders.field_purchase7e_013
import Projection.Orders.field_purchase7e_024
import Projection.Orders.field_purchase7e_049
import Projection.Orders.field_purchase7e_057
import Projection.Orders.field_purchase7e_067
import Projection.Orders.field_purchase7e_072
import Projection.Orders.field_purchase7e_084
import Projection.Orders.field_purchase7e_099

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
theorem sold_purchase7e : sale_purchase7e.Sound 7 ⟨295000,319700⟩ 0 sale_purchase7e.terms.size := by
  rw [capacity_purchase7e]
  exact (Hinge.Market.Sound.append (Hinge.Market.Sound.append (Hinge.Market.Sound.append field_purchase7e_000 field_purchase7e_013) (Hinge.Market.Sound.append field_purchase7e_024 field_purchase7e_049)) (Hinge.Market.Sound.append (Hinge.Market.Sound.append field_purchase7e_057 field_purchase7e_067) (Hinge.Market.Sound.append field_purchase7e_072 (Hinge.Market.Sound.append field_purchase7e_084 field_purchase7e_099))))
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.sold_purchase7e
