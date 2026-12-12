import Projection.Rates
import Projection.ChartE
import Projection.Orders.purchase8b
import Projection.Revenue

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
def cells_purchase8b0 : Ordinate := integerAt (signed 10141204801825835211973625643008 (bundleData% "data/projection/amount/purchase8b0/cells.bin" 13 724790))
def host_purchase8b0 : Ordinate := integerAt buyb
end
end L128.Bound23.Price.Projection

