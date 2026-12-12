import Projection.Design
import Projection.Reader

namespace L128.Bound23.Price.Projection
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def frame810 := (bundleData% "data/projection/design810.bin" 12 9).toList
theorem design810 : design 8 1 0 frame810 = true := by decide +kernel
#print axioms design810
end L128.Bound23.Price.Projection
