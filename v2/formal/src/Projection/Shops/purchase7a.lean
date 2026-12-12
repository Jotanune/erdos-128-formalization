import Projection.Orders.field_purchase7a_000
import Projection.Orders.field_purchase7a_009
import Projection.Orders.field_purchase7a_015
import Projection.Orders.field_purchase7a_026
import Projection.Orders.field_purchase7a_049
import Projection.Orders.field_purchase7a_056
import Projection.Orders.field_purchase7a_065
import Projection.Orders.field_purchase7a_069
import Projection.Orders.field_purchase7a_074
import Projection.Orders.field_purchase7a_084
import Projection.Orders.field_purchase7a_095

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
theorem sold_purchase7a : sale_purchase7a.Sound 7 ⟨295000,319700⟩ 0 sale_purchase7a.terms.size := by
  rw [capacity_purchase7a]
  exact (Hinge.Market.Sound.append (Hinge.Market.Sound.append (Hinge.Market.Sound.append field_purchase7a_000 field_purchase7a_009) (Hinge.Market.Sound.append field_purchase7a_015 (Hinge.Market.Sound.append field_purchase7a_026 field_purchase7a_049))) (Hinge.Market.Sound.append (Hinge.Market.Sound.append field_purchase7a_056 (Hinge.Market.Sound.append field_purchase7a_065 field_purchase7a_069)) (Hinge.Market.Sound.append field_purchase7a_074 (Hinge.Market.Sound.append field_purchase7a_084 field_purchase7a_095))))
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.sold_purchase7a
