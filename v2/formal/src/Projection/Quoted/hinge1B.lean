import Projection.Rates
import Projection.ChartB
import Projection.Cards.hinge1B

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
def cells_hinge1B : Ordinate := integerAt (signed 2361183241434822606848 (bundleData% "data/projection/amount/hinge1B/cells.bin" 9 42083))
def host_hinge1B : Ordinate := integerAt (signed 604462909807314587353088 (bundleData% "data/projection/amount/hinge1B/host.bin" 10 1897))
end
end L128.Bound23.Price.Projection

