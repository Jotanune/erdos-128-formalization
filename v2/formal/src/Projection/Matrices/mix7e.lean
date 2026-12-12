import Projection.Mixer
import Projection.Grids.full_mix7e
import Projection.Grids.mid_mix7e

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
def mix7e : Mixer := ⟨full_mix7e,mid_mix7e,
  bundleData% "data/projection/coeff/mix7escale.bin" 2 107,
  bundleData% "data/projection/coeff/mix7esites.bin" 2 107,128,
  bundleData% "data/projection/coeff/mix7eplaces.bin" 4 13696⟩
end
end L128.Bound23.Price.Projection

