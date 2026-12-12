import Projection.Books

namespace L128.Bound23.Price.Projection
open Host
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def ext10_1344 : Family := bundleData% "data/projection/hints10_1344.bin" 12 32768
theorem cell10_1344 : Covered 9 h9 h10 1344 1408 :=
  slice_correct (ds:=ext10_1344) (by native_decide)

#print axioms cell10_1344
end L128.Bound23.Price.Projection
