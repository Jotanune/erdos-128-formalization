import Operator.Apply

namespace L128.Bound23.Operator.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def pack082 : List Decomp := operatorData% "data/operator/D082.bin"
def values082 : List Quote := operatorQuote% "data/operator/Q082.bin"
theorem psd082 : pack082.all Decomp.test = true := by native_decide
theorem base082 : pack082.all (fun d => d.stencil.test) = true := by decide +kernel
theorem projection082 : confirms Price.Atlas.page pack082 values082 = true := by native_decide
theorem paid082 : Approved.{u} values082 :=
  obtain_all Price.Atlas.complete psd082 base082 projection082
#print axioms paid082
end L128.Bound23.Operator.Data
