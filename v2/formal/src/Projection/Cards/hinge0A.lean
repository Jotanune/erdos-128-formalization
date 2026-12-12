import Projection.Rates
import Projection.Grids.mat_hinge0A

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
def card_hinge0A : SquareCard := ⟨mat_hinge0A,
  bundleData% "data/projection/coeff/hinge0Ascale.bin" 2 1,1024,
  bundleData% "data/projection/coeff/hinge0Aplaces.bin" 4 1024⟩
end
end L128.Bound23.Price.Projection

