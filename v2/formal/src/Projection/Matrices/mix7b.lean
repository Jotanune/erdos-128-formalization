import Projection.Mixer
import Projection.Grids.full_mix7b
import Projection.Grids.mid_mix7b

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
def mix7b : Mixer := ⟨full_mix7b,mid_mix7b,
  bundleData% "data/projection/coeff/mix7bscale.bin" 2 107,
  bundleData% "data/projection/coeff/mix7bsites.bin" 2 107,128,
  bundleData% "data/projection/coeff/mix7bplaces.bin" 4 13696⟩
end
end L128.Bound23.Price.Projection

