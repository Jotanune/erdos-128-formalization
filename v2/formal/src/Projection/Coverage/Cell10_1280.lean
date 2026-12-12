import Projection.Books

namespace L128.Bound23.Price.Projection
open Host
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def ext10_1280 : Family := bundleData% "data/projection/hints10_1280.bin" 12 32768
theorem cell10_1280 : Covered 9 h9 h10 1280 1344 :=
  slice_correct (ds:=ext10_1280) (by native_decide)

#print axioms cell10_1280
end L128.Bound23.Price.Projection
