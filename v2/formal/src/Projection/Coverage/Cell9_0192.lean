import Projection.Books

namespace L128.Bound23.Price.Projection
open Host
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def ext9_0192 : Family := bundleData% "data/projection/hints9_0192.bin" 12 16384
theorem cell9_0192 : Covered 8 h8 h9 192 256 :=
  slice_correct (ds:=ext9_0192) (by native_decide)

#print axioms cell9_0192
end L128.Bound23.Price.Projection
