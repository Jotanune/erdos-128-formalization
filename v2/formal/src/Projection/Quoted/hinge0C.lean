import Projection.Rates
import Projection.ChartC
import Projection.Cards.hinge0C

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
def cells_hinge0C : Ordinate := integerAt (signed 604462909807314587353088 (bundleData% "data/projection/amount/hinge0C/cells.bin" 10 148237))
def host_hinge0C : Ordinate := integerAt (signed 604462909807314587353088 (bundleData% "data/projection/amount/hinge0C/host.bin" 10 1897))
end
end L128.Bound23.Price.Projection

