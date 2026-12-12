import Projection.Twins
import Projection.Markers4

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
def totals4a : Array ℤ := (signed 39614081257132168796771975168 (bundleData% "data/projection/measured4/a.bin" 12 12172))
def totals4b : Array ℤ := (signed 39614081257132168796771975168 (bundleData% "data/projection/measured4/b.bin" 12 12172))
def swap4 := bundleData% "data/projection/measured4Swap.bin" 2 4200
theorem mirrored4 : Mirrored marked4 := mirrored (q:=swap4) (by native_decide)
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.mirrored4
