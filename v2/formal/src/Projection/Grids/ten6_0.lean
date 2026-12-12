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
def ten6_0 : Blocks := bindGrids 512 [(0, 0), (37, 3), (49, 4), (0, 0), (130, 20), (123, 16), (61, 9), (116, 5), (68, 7), (74, 7), (150, 28), (102, 12), (133, 9), (154, 20), (134, 22), (56, 1), (134, 4), (114, 9), (85, 16), (256, 42), (145, 39), (189, 53), (274, 64), (170, 38), (247, 16), (259, 55), (296, 77), (163, 38), (317, 63), (220, 52), (181, 24), (215, 16), (121, 20), (222, 54), (383, 75), (141, 9), (182, 23), (59, 1)]
  (signed 140737488355328 (bundleData% "data/projection/ten6_0/cols.bin" 6 208070))
  (signed 154742504910672534362390528 (bundleData% "data/projection/ten6_0/matrix.bin" 11 582961))
end
end L128.Bound23.Price.Projection

