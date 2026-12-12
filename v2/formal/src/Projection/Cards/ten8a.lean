import Projection.Rates
import Projection.Grids.mat_ten8a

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
def card_ten8a : SquareCard := ⟨mat_ten8a,
  bundleData% "data/projection/coeff/ten8ascale.bin" 2 410,256,
  bundleData% "data/projection/coeff/ten8aplaces.bin" 4 104960⟩
end
end L128.Bound23.Price.Projection

