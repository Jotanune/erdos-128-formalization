import Projection.Rates
import Projection.Grids.mat_hinge0C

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
def card_hinge0C : SquareCard := ⟨mat_hinge0C,
  bundleData% "data/projection/coeff/hinge0Cscale.bin" 2 14,2048,
  bundleData% "data/projection/coeff/hinge0Cplaces.bin" 4 28672⟩
end
end L128.Bound23.Price.Projection

