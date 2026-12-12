import Operator.Apply

namespace L128.Bound23.Operator.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def pack021 : List Decomp := operatorData% "data/operator/D021.bin"
def values021 : List Quote := operatorQuote% "data/operator/Q021.bin"
theorem psd021 : pack021.all Decomp.test = true := by native_decide
theorem base021 : pack021.all (fun d => d.stencil.test) = true := by decide +kernel
theorem projection021 : confirms Price.Atlas.page pack021 values021 = true := by native_decide
theorem paid021 : Approved.{u} values021 :=
  obtain_all Price.Atlas.complete psd021 base021 projection021
#print axioms paid021
end L128.Bound23.Operator.Data
