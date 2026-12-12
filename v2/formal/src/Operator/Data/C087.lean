import Operator.Apply

namespace L128.Bound23.Operator.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def pack087 : List Decomp := operatorData% "data/operator/D087.bin"
def values087 : List Quote := operatorQuote% "data/operator/Q087.bin"
theorem psd087 : pack087.all Decomp.test = true := by native_decide
theorem base087 : pack087.all (fun d => d.stencil.test) = true := by decide +kernel
theorem projection087 : confirms Price.Atlas.page pack087 values087 = true := by native_decide
theorem paid087 : Approved.{u} values087 :=
  obtain_all Price.Atlas.complete psd087 base087 projection087
#print axioms paid087
end L128.Bound23.Operator.Data
