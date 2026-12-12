import Projection.Rates
import Projection.Grids.mat_hinge1B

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
def card_hinge1B : SquareCard := ⟨mat_hinge1B,
  bundleData% "data/projection/coeff/hinge1Bscale.bin" 2 3,4096,
  bundleData% "data/projection/coeff/hinge1Bplaces.bin" 4 12288⟩
end
end L128.Bound23.Price.Projection

