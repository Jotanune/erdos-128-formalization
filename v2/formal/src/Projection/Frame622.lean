import Projection.Design
import Projection.Reader

namespace L128.Bound23.Price.Projection
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def frame622 := (bundleData% "data/projection/design622.bin" 12 1260).toList
theorem design622 : design 6 2 2 frame622 = true := by decide +kernel
#print axioms design622
end L128.Bound23.Price.Projection
