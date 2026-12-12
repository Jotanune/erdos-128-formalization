import Projection.Mixer
import Projection.Grids.full_mix5c
import Projection.Grids.mid_mix5c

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
def mix5c : Mixer := ⟨full_mix5c,mid_mix5c,
  bundleData% "data/projection/coeff/mix5cscale.bin" 2 14,
  bundleData% "data/projection/coeff/mix5csites.bin" 2 14,2048,
  bundleData% "data/projection/coeff/mix5cplaces.bin" 4 28672⟩
end
end L128.Bound23.Price.Projection

