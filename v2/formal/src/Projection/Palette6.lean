import Projection.Palette
import Projection.Reader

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
def map6 : Finder := ⟨bundleData% "data/projection/off6.bin" 2 5858,bundleData% "data/projection/idx6.bin" 2 7323⟩
def palette6 : Palette := ⟨map6,bundleData% "data/projection/tint6.bin" 2 104960⟩
end
end L128.Bound23.Price.Projection

