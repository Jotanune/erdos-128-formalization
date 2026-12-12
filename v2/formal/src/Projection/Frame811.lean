import Projection.Design
import Projection.Reader

namespace L128.Bound23.Price.Projection
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def frame811 := (bundleData% "data/projection/design811.bin" 12 90).toList
theorem design811 : design 8 1 1 frame811 = true := by decide +kernel
#print axioms design811
end L128.Bound23.Price.Projection
