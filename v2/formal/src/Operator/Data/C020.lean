import Operator.Apply

namespace L128.Bound23.Operator.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def pack020 : List Decomp := operatorData% "data/operator/D020.bin"
def values020 : List Quote := operatorQuote% "data/operator/Q020.bin"
theorem psd020 : pack020.all Decomp.test = true := by native_decide
theorem base020 : pack020.all (fun d => d.stencil.test) = true := by decide +kernel
theorem projection020 : confirms Price.Atlas.page pack020 values020 = true := by native_decide
theorem paid020 : Approved.{u} values020 :=
  obtain_all Price.Atlas.complete psd020 base020 projection020
#print axioms paid020
end L128.Bound23.Operator.Data
