import Projection.Design
import Projection.Reader

namespace L128.Bound23.Price.Projection
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def frame433 := (bundleData% "data/projection/design433.bin" 12 4200).toList
theorem design433 : design 4 3 3 frame433 = true := by decide +kernel
#print axioms design433
end L128.Bound23.Price.Projection
