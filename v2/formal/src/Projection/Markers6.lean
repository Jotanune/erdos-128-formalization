import Projection.Sites
import Projection.Frame811
import Projection.Reader
import Projection.Frame622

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
def marked6 := (bundleData% "data/projection/markers6.bin" 60 1260).toList.map unpack
theorem marks6 : Markers 6 2 marked6 frame811 :=
  anchors design622 (by native_decide) (by native_decide)
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.marks6
