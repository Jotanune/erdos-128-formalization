import Projection.Grids.ok_five_1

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
def row_five_1 : Small := ⟨five_1,
  (signed 9223372036854775808 (bundleData% "data/projection/five_1/height.bin" 8 410)), 100000000, 1000000093690292517⟩
end
end L128.Bound23.Price.Projection

