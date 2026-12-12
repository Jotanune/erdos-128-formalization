import Projection.Sites
import Projection.Triple
import Projection.Reader
import Projection.Frame433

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
def marked4 := (bundleData% "data/projection/markers4.bin" 60 4200).toList.map unpack
theorem marks4 : Markers 4 3 marked4 frame730 :=
  anchors design433 (by native_decide) (by native_decide)
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.marks4
