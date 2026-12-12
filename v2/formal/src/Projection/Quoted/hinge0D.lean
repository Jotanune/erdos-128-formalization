import Projection.Rates
import Projection.ChartD
import Projection.Cards.hinge0D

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
def cells_hinge0D : Ordinate := integerAt (signed 604462909807314587353088 (bundleData% "data/projection/amount/hinge0D/cells.bin" 10 78146))
def host_hinge0D : Ordinate := integerAt (signed 604462909807314587353088 (bundleData% "data/projection/amount/hinge0D/host.bin" 10 1897))
end
end L128.Bound23.Price.Projection

