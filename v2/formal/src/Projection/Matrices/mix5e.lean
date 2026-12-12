import Projection.Mixer
import Projection.Grids.full_mix5e
import Projection.Grids.mid_mix5e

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
def mix5e : Mixer := ⟨full_mix5e,mid_mix5e,
  bundleData% "data/projection/coeff/mix5escale.bin" 2 14,
  bundleData% "data/projection/coeff/mix5esites.bin" 2 14,2048,
  bundleData% "data/projection/coeff/mix5eplaces.bin" 4 28672⟩
end
end L128.Bound23.Price.Projection

