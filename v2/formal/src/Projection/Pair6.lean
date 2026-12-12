import Projection.Twins
import Projection.Markers6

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
def totals6a : Array ℤ := (signed 154742504910672534362390528 (bundleData% "data/projection/measured6/a.bin" 11 12172))
def totals6b : Array ℤ := (signed 154742504910672534362390528 (bundleData% "data/projection/measured6/b.bin" 11 12172))
def swap6 := bundleData% "data/projection/measured6Swap.bin" 2 1260
theorem mirrored6 : Mirrored marked6 := mirrored (q:=swap6) (by native_decide)
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.mirrored6
