import Operator.Apply

namespace L128.Bound23.Operator.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def pack061 : List Decomp := operatorData% "data/operator/D061.bin"
def values061 : List Quote := operatorQuote% "data/operator/Q061.bin"
theorem psd061 : pack061.all Decomp.test = true := by native_decide
theorem base061 : pack061.all (fun d => d.stencil.test) = true := by decide +kernel
theorem projection061 : confirms Price.Atlas.page pack061 values061 = true := by native_decide
theorem paid061 : Approved.{u} values061 :=
  obtain_all Price.Atlas.complete psd061 base061 projection061
#print axioms paid061
end L128.Bound23.Operator.Data
