import Projection.Rates
import Projection.ChartD
import Projection.Orders.purchase7d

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
def cells_purchase7d0 : Ordinate := integerAt (signed 47890485652059026823698344598447161988085597568237568 (bundleData% "data/projection/amount/purchase7d0/cells.bin" 22 78146))
def host_purchase7d0 : Ordinate := integerAt (signed 12259964326927110866866776217202473468949912977468817408 (bundleData% "data/projection/amount/purchase7d0/host.bin" 23 1897))
end
end L128.Bound23.Price.Projection

