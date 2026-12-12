import Operator.Apply

namespace L128.Bound23.Operator.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def pack042 : List Decomp := operatorData% "data/operator/D042.bin"
def values042 : List Quote := operatorQuote% "data/operator/Q042.bin"
theorem psd042 : pack042.all Decomp.test = true := by native_decide
theorem base042 : pack042.all (fun d => d.stencil.test) = true := by decide +kernel
theorem projection042 : confirms Price.Atlas.page pack042 values042 = true := by native_decide
theorem paid042 : Approved.{u} values042 :=
  obtain_all Price.Atlas.complete psd042 base042 projection042
#print axioms paid042
end L128.Bound23.Operator.Data
