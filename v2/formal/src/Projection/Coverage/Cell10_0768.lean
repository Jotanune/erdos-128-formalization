import Projection.Books

namespace L128.Bound23.Price.Projection
open Host
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def ext10_0768 : Family := bundleData% "data/projection/hints10_0768.bin" 12 32768
theorem cell10_0768 : Covered 9 h9 h10 768 832 :=
  slice_correct (ds:=ext10_0768) (by native_decide)

#print axioms cell10_0768
end L128.Bound23.Price.Projection
