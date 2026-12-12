import Projection.Mixer
import Projection.Grids.full_mix5d
import Projection.Grids.mid_mix5d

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
def mix5d : Mixer := ⟨full_mix5d,mid_mix5d,
  bundleData% "data/projection/coeff/mix5dscale.bin" 2 14,
  bundleData% "data/projection/coeff/mix5dsites.bin" 2 14,2048,
  bundleData% "data/projection/coeff/mix5dplaces.bin" 4 28672⟩
end
end L128.Bound23.Price.Projection

