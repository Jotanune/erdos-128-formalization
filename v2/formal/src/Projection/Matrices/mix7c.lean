import Projection.Mixer
import Projection.Grids.full_mix7c
import Projection.Grids.mid_mix7c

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
def mix7c : Mixer := ⟨full_mix7c,mid_mix7c,
  bundleData% "data/projection/coeff/mix7cscale.bin" 2 107,
  bundleData% "data/projection/coeff/mix7csites.bin" 2 107,128,
  bundleData% "data/projection/coeff/mix7cplaces.bin" 4 13696⟩
end
end L128.Bound23.Price.Projection

