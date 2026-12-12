import Operator.Apply

namespace L128.Bound23.Operator.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def pack091 : List Decomp := operatorData% "data/operator/D091.bin"
def values091 : List Quote := operatorQuote% "data/operator/Q091.bin"
theorem psd091 : pack091.all Decomp.test = true := by native_decide
theorem base091 : pack091.all (fun d => d.stencil.test) = true := by decide +kernel
theorem projection091 : confirms Price.Atlas.page pack091 values091 = true := by native_decide
theorem paid091 : Approved.{u} values091 :=
  obtain_all Price.Atlas.complete psd091 base091 projection091
#print axioms paid091
end L128.Bound23.Operator.Data
