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
def mid_mix7b : Blocks := bindGrids 2048 [(0, 0), (54, 8), (29, 8), (36, 9), (0, 0), (0, 0), (50, 4), (72, 4), (27, 1), (44, 4), (33, 6), (29, 3), (45, 4), (41, 5), (27, 5), (34, 13), (33, 7), (56, 1), (42, 4), (35, 5), (25, 2), (32, 1), (23, 2), (42, 10), (28, 4), (34, 4), (28, 6), (33, 11), (31, 1), (39, 5), (44, 2), (33, 3), (30, 4), (36, 3), (27, 2), (24, 2), (37, 3), (29, 1), (40, 4), (31, 1), (32, 5), (38, 1), (38, 1), (30, 2), (26, 2), (36, 2), (35, 2), (96, 2), (40, 12), (37, 13), (48, 2), (27, 7), (34, 7), (64, 4), (48, 13), (42, 15), (32, 6), (25, 2), (46, 8), (43, 3), (40, 8), (32, 8), (27, 3), (80, 1), (45, 13), (60, 7), (31, 12), (52, 9), (39, 15), (38, 8), (30, 11), (35, 4), (38, 5), (36, 12), (34, 8), (29, 9), (29, 3), (32, 2), (25, 5), (48, 5), (36, 9), (38, 7), (44, 5), (34, 5), (36, 5), (42, 1), (28, 4), (72, 1), (54, 5), (35, 8), (44, 11), (31, 12), (33, 5), (26, 4), (56, 4), (42, 13), (30, 7), (26, 3), (68, 2), (51, 3), (29, 3), (40, 4), (52, 3), (44, 1), (66, 2), (50, 1), (65, 1)]
  (signed 140737488355328 (bundleData% "data/projection/mid_mix7b/cols.bin" 6 21086))
  (signed 154742504910672534362390528 (bundleData% "data/projection/mid_mix7b/matrix.bin" 11 91562))
end
end L128.Bound23.Price.Projection

