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
def ten6_1 : Blocks := bindGrids 512 [(66, 1), (37, 4), (49, 5), (31, 3), (130, 27), (123, 21), (61, 12), (116, 10), (68, 9), (74, 9), (150, 32), (102, 15), (133, 18), (154, 27), (134, 25), (56, 5), (134, 12), (114, 14), (85, 15), (256, 51), (145, 41), (189, 59), (274, 73), (170, 36), (247, 29), (259, 67), (296, 83), (163, 40), (317, 74), (220, 59), (181, 29), (215, 28), (121, 29), (222, 57), (383, 86), (141, 17), (182, 29), (59, 3)]
  (signed 140737488355328 (bundleData% "data/projection/ten6_1/cols.bin" 6 247344))
  (signed 154742504910672534362390528 (bundleData% "data/projection/ten6_1/matrix.bin" 11 585668))
end
end L128.Bound23.Price.Projection

