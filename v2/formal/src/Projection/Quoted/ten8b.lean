import Projection.Rates
import Projection.ChartE
import Projection.Cards.ten8b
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
def cells_ten8b : Ordinate := integerAt (signed 39614081257132168796771975168 (bundleData% "data/projection/amount/ten8b/cells.bin" 12 724790))
def host_ten8b : Ordinate := integerAt gram8b
end
end L128.Bound23.Price.Projection

