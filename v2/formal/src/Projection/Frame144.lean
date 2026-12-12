import Projection.Design
import Projection.Reader

namespace L128.Bound23.Price.Projection
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def frame144 := (bundleData% "data/projection/design144.bin" 12 630).toList
theorem design144 : design 1 4 4 frame144 = true := by decide +kernel
#print axioms design144
end L128.Bound23.Price.Projection
