import Operator.Apply

namespace L128.Bound23.Operator.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def pack022 : List Decomp := operatorData% "data/operator/D022.bin"
def values022 : List Quote := operatorQuote% "data/operator/Q022.bin"
theorem psd022 : pack022.all Decomp.test = true := by native_decide
theorem base022 : pack022.all (fun d => d.stencil.test) = true := by decide +kernel
theorem projection022 : confirms Price.Atlas.page pack022 values022 = true := by native_decide
theorem paid022 : Approved.{u} values022 :=
  obtain_all Price.Atlas.complete psd022 base022 projection022
#print axioms paid022
end L128.Bound23.Operator.Data
