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
def mat_pin2C : Blocks := bindGrids 2048 [(650, 11), (245, 63), (107, 11), (158, 22), (105, 10), (395, 53), (198, 45), (287, 42), (180, 46), (141, 34), (122, 21), (236, 31), (157, 27), (210, 14)]
  (signed 2147483648 (bundleData% "data/projection/mat_pin2C/cols.bin" 4 100318))
  (signed 9223372036854775808 (bundleData% "data/projection/mat_pin2C/matrix.bin" 8 501181))
end
end L128.Bound23.Price.Projection

