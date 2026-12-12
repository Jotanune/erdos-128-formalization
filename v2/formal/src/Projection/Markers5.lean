import Projection.Sites
import Projection.Frame711
import Projection.Reader
import Projection.Frame522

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
def marked5 := (bundleData% "data/projection/markers5.bin" 60 756).toList.map unpack
theorem marks5 : Markers 5 2 marked5 frame711 :=
  anchors design522 (by native_decide) (by native_decide)
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.marks5
