import Projection.Design
import Projection.Reader

namespace L128.Bound23.Price.Projection
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def frame711 := (bundleData% "data/projection/design711.bin" 12 72).toList
theorem design711 : design 7 1 1 frame711 = true := by decide +kernel
#print axioms design711
end L128.Bound23.Price.Projection
