import Operator.Apply

namespace L128.Bound23.Operator.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def pack023 : List Decomp := operatorData% "data/operator/D023.bin"
def values023 : List Quote := operatorQuote% "data/operator/Q023.bin"
theorem psd023 : pack023.all Decomp.test = true := by native_decide
theorem base023 : pack023.all (fun d => d.stencil.test) = true := by decide +kernel
theorem projection023 : confirms Price.Atlas.page pack023 values023 = true := by native_decide
theorem paid023 : Approved.{u} values023 :=
  obtain_all Price.Atlas.complete psd023 base023 projection023
#print axioms paid023
end L128.Bound23.Operator.Data
