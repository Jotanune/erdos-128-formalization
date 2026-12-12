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
def mid_mix7d : Blocks := bindGrids 2048 [(0, 0), (54, 6), (29, 9), (36, 7), (0, 0), (0, 0), (50, 4), (72, 3), (0, 0), (44, 4), (33, 5), (29, 3), (45, 4), (41, 2), (27, 4), (34, 14), (33, 8), (56, 1), (42, 4), (35, 4), (25, 2), (32, 1), (23, 1), (42, 9), (28, 4), (34, 3), (28, 4), (33, 8), (31, 2), (39, 3), (44, 1), (33, 2), (30, 5), (36, 3), (27, 2), (24, 1), (37, 3), (29, 2), (40, 3), (31, 2), (32, 3), (38, 1), (0, 0), (30, 1), (26, 1), (36, 2), (0, 0), (0, 0), (40, 13), (37, 11), (48, 4), (27, 4), (34, 7), (64, 3), (48, 13), (42, 14), (32, 6), (25, 1), (46, 8), (43, 4), (40, 9), (32, 8), (27, 4), (80, 1), (45, 12), (60, 5), (31, 10), (52, 7), (39, 15), (38, 6), (30, 9), (35, 5), (38, 4), (36, 11), (34, 6), (29, 9), (29, 3), (32, 1), (25, 4), (48, 3), (36, 12), (38, 6), (44, 4), (34, 6), (36, 4), (0, 0), (28, 4), (72, 1), (54, 7), (35, 8), (44, 9), (31, 11), (33, 2), (26, 4), (56, 3), (42, 13), (30, 6), (26, 1), (0, 0), (51, 4), (29, 3), (40, 4), (52, 3), (44, 1), (0, 0), (50, 1), (0, 0)]
  (signed 140737488355328 (bundleData% "data/projection/mid_mix7d/cols.bin" 6 18598))
  (signed 154742504910672534362390528 (bundleData% "data/projection/mid_mix7d/matrix.bin" 11 77552))
end
end L128.Bound23.Price.Projection

