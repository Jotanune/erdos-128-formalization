import Operator.Apply

namespace L128.Bound23.Operator.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def pack089 : List Decomp := operatorData% "data/operator/D089.bin"
def values089 : List Quote := operatorQuote% "data/operator/Q089.bin"
theorem psd089 : pack089.all Decomp.test = true := by native_decide
theorem base089 : pack089.all (fun d => d.stencil.test) = true := by decide +kernel
theorem projection089 : confirms Price.Atlas.page pack089 values089 = true := by native_decide
theorem paid089 : Approved.{u} values089 :=
  obtain_all Price.Atlas.complete psd089 base089 projection089
#print axioms paid089
end L128.Bound23.Operator.Data
