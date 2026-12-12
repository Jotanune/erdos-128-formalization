import Projection.NineLine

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
def letter_a : Nine.Account := ⟨integerAt (signed 154742504910672534362390528 (bundleData% "data/projection/nine/al.bin" 11 410)),
  integerAt (signed 154742504910672534362390528 (bundleData% "data/projection/nine/ar.bin" 11 410)),
  integerAt (signed 154742504910672534362390528 (bundleData% "data/projection/nine/aa.bin" 11 107)),
  integerAt (signed 154742504910672534362390528 (bundleData% "data/projection/nine/ab.bin" 11 107))⟩
end
end L128.Bound23.Price.Projection

