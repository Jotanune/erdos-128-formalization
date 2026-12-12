import Projection.Rates
import Projection.Grids.mat_hinge0D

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
def card_hinge0D : SquareCard := ⟨mat_hinge0D,
  bundleData% "data/projection/coeff/hinge0Dscale.bin" 2 107,128,
  bundleData% "data/projection/coeff/hinge0Dplaces.bin" 4 13696⟩
end
end L128.Bound23.Price.Projection

