import Projection.Rates
import Projection.Grids.mat_pin0B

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
def card_pin0B : SquareCard := ⟨mat_pin0B,
  bundleData% "data/projection/coeff/pin0Bscale.bin" 2 3,4096,
  bundleData% "data/projection/coeff/pin0Bplaces.bin" 4 12288⟩
end
end L128.Bound23.Price.Projection

