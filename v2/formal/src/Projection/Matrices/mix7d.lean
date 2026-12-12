import Projection.Mixer
import Projection.Grids.full_mix7d
import Projection.Grids.mid_mix7d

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
def mix7d : Mixer := ⟨full_mix7d,mid_mix7d,
  bundleData% "data/projection/coeff/mix7dscale.bin" 2 107,
  bundleData% "data/projection/coeff/mix7dsites.bin" 2 107,128,
  bundleData% "data/projection/coeff/mix7dplaces.bin" 4 13696⟩
end
end L128.Bound23.Price.Projection

