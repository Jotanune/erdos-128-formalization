import Projection.TenLine
import Projection.Rates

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
def line_a : Affine := ⟨integerAt (signed 154742504910672534362390528 (bundleData% "data/projection/line/tenaL.bin" 11 410)), integerAt (signed 154742504910672534362390528 (bundleData% "data/projection/line/tenaH.bin" 11 410))⟩
def line_b : Affine := ⟨integerAt (signed 154742504910672534362390528 (bundleData% "data/projection/line/tenbL.bin" 11 410)), integerAt (signed 154742504910672534362390528 (bundleData% "data/projection/line/tenbH.bin" 11 410))⟩
def upperPair : PairLines := ⟨line_a,line_b⟩
theorem entered : checks .ten upperPair.tenUse=true := by native_decide
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.entered
