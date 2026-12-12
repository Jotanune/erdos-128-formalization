import Projection.Mixer
import Projection.Grids.full_mix5a
import Projection.Grids.mid_mix5a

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
def mix5a : Mixer := ⟨full_mix5a,mid_mix5a,
  bundleData% "data/projection/coeff/mix5ascale.bin" 2 14,
  bundleData% "data/projection/coeff/mix5asites.bin" 2 14,2048,
  bundleData% "data/projection/coeff/mix5aplaces.bin" 4 28672⟩
end
end L128.Bound23.Price.Projection

