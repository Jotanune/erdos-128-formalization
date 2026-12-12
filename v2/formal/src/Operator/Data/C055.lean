import Operator.Apply

namespace L128.Bound23.Operator.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def pack055 : List Decomp := operatorData% "data/operator/D055.bin"
def values055 : List Quote := operatorQuote% "data/operator/Q055.bin"
theorem psd055 : pack055.all Decomp.test = true := by native_decide
theorem base055 : pack055.all (fun d => d.stencil.test) = true := by decide +kernel
theorem projection055 : confirms Price.Atlas.page pack055 values055 = true := by native_decide
theorem paid055 : Approved.{u} values055 :=
  obtain_all Price.Atlas.complete psd055 base055 projection055
#print axioms paid055
end L128.Bound23.Operator.Data
