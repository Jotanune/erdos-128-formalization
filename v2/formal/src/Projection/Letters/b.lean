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
def letter_b : Nine.Account := ⟨integerAt (signed 154742504910672534362390528 (bundleData% "data/projection/nine/bl.bin" 11 410)),
  integerAt (signed 154742504910672534362390528 (bundleData% "data/projection/nine/br.bin" 11 410)),
  integerAt (signed 154742504910672534362390528 (bundleData% "data/projection/nine/ba.bin" 11 107)),
  integerAt (signed 604462909807314587353088 (bundleData% "data/projection/nine/bb.bin" 10 107))⟩
end
end L128.Bound23.Price.Projection

