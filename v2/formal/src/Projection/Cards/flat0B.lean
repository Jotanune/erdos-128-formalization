import Projection.Rates
import Projection.Grids.mat_flat0B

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
def card_flat0B : SquareCard := ⟨mat_flat0B,
  bundleData% "data/projection/coeff/flat0Bscale.bin" 2 3,4096,
  bundleData% "data/projection/coeff/flat0Bplaces.bin" 4 12288⟩
end
end L128.Bound23.Price.Projection

