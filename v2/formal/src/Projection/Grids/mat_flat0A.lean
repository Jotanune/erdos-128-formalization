import Projection.Ink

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
def mat_flat0A : Blocks := bindGrids 2048 [(35, 7)]
  (signed 2147483648 (bundleData% "data/projection/mat_flat0A/cols.bin" 4 245))
  (signed 9223372036854775808 (bundleData% "data/projection/mat_flat0A/matrix.bin" 8 630))
end
end L128.Bound23.Price.Projection

