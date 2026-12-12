import Projection.Rates
import Projection.ChartC
import Projection.Matrices.mix5b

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
def cells_mix5b1 : Ordinate := integerAt (signed 39614081257132168796771975168 (bundleData% "data/projection/amount/mix5b1/cells.bin" 12 148237))
def host_mix5b1 : Ordinate := integerAt (signed 10141204801825835211973625643008 (bundleData% "data/projection/amount/mix5b1/host.bin" 13 1897))
end
end L128.Bound23.Price.Projection

