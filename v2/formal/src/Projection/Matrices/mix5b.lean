import Projection.Mixer
import Projection.Grids.full_mix5b
import Projection.Grids.mid_mix5b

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
def mix5b : Mixer := ⟨full_mix5b,mid_mix5b,
  bundleData% "data/projection/coeff/mix5bscale.bin" 2 14,
  bundleData% "data/projection/coeff/mix5bsites.bin" 2 14,2048,
  bundleData% "data/projection/coeff/mix5bplaces.bin" 4 28672⟩
end
end L128.Bound23.Price.Projection

