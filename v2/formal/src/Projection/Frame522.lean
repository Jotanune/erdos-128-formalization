import Projection.Design
import Projection.Reader

namespace L128.Bound23.Price.Projection
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def frame522 := (bundleData% "data/projection/design522.bin" 12 756).toList
theorem design522 : design 5 2 2 frame522 = true := by decide +kernel
#print axioms design522
end L128.Bound23.Price.Projection
