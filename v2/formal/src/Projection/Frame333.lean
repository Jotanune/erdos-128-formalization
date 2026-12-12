import Projection.Design
import Projection.Reader

namespace L128.Bound23.Price.Projection
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def frame333 := (bundleData% "data/projection/design333.bin" 12 1680).toList
theorem design333 : design 3 3 3 frame333 = true := by decide +kernel
#print axioms design333
end L128.Bound23.Price.Projection
