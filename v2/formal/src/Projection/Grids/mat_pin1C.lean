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
def mat_pin1C : Blocks := bindGrids 2048 [(650, 17), (245, 63), (107, 20), (158, 29), (105, 17), (395, 60), (198, 48), (287, 50), (180, 48), (141, 38), (122, 27), (236, 41), (157, 31), (210, 18)]
  (signed 2147483648 (bundleData% "data/projection/mat_pin1C/cols.bin" 4 118161))
  (signed 9223372036854775808 (bundleData% "data/projection/mat_pin1C/matrix.bin" 8 501181))
end
end L128.Bound23.Price.Projection

