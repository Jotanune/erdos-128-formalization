import Projection.Books

namespace L128.Bound23.Price.Projection
open Host
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def ext10_0000 : Family := bundleData% "data/projection/hints10_0000.bin" 12 32768
theorem cell10_0000 : Covered 9 h9 h10 0 64 :=
  slice_correct (ds:=ext10_0000) (by native_decide)

#print axioms cell10_0000
end L128.Bound23.Price.Projection
