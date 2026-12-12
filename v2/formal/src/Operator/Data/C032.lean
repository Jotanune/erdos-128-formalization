import Operator.Apply

namespace L128.Bound23.Operator.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def pack032 : List Decomp := operatorData% "data/operator/D032.bin"
def values032 : List Quote := operatorQuote% "data/operator/Q032.bin"
theorem psd032 : pack032.all Decomp.test = true := by native_decide
theorem base032 : pack032.all (fun d => d.stencil.test) = true := by decide +kernel
theorem projection032 : confirms Price.Atlas.page pack032 values032 = true := by native_decide
theorem paid032 : Approved.{u} values032 :=
  obtain_all Price.Atlas.complete psd032 base032 projection032
#print axioms paid032
end L128.Bound23.Operator.Data
