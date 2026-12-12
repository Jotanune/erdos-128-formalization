import Operator.Apply

namespace L128.Bound23.Operator.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def pack093 : List Decomp := operatorData% "data/operator/D093.bin"
def values093 : List Quote := operatorQuote% "data/operator/Q093.bin"
theorem psd093 : pack093.all Decomp.test = true := by native_decide
theorem base093 : pack093.all (fun d => d.stencil.test) = true := by decide +kernel
theorem projection093 : confirms Price.Atlas.page pack093 values093 = true := by native_decide
theorem paid093 : Approved.{u} values093 :=
  obtain_all Price.Atlas.complete psd093 base093 projection093
#print axioms paid093
end L128.Bound23.Operator.Data
