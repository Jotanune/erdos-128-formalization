import Projection.Design
import Projection.Reader

namespace L128.Bound23.Price.Projection
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def frame710 := (bundleData% "data/projection/design710.bin" 12 8).toList
theorem design710 : design 7 1 0 frame710 = true := by decide +kernel
#print axioms design710
end L128.Bound23.Price.Projection
