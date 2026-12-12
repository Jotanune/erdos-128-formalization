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
def map4 : Finder := ⟨bundleData% "data/projection/off4.bin" 2 1541,bundleData% "data/projection/idx4.bin" 2 1927⟩
def palette4 : Palette := ⟨map4,bundleData% "data/projection/tint4.bin" 2 13696⟩
end
end L128.Bound23.Price.Projection

