import Projection.Grids.ok_five_3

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
def row_five_3 : Small := ⟨five_3,
  (signed 9223372036854775808 (bundleData% "data/projection/five_3/height.bin" 8 410)), 100000000, 1000000000000000000⟩
end
end L128.Bound23.Price.Projection

