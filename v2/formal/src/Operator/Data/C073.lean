import Operator.Apply

namespace L128.Bound23.Operator.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def pack073 : List Decomp := operatorData% "data/operator/D073.bin"
def values073 : List Quote := operatorQuote% "data/operator/Q073.bin"
theorem psd073 : pack073.all Decomp.test = true := by native_decide
theorem base073 : pack073.all (fun d => d.stencil.test) = true := by decide +kernel
theorem projection073 : confirms Price.Atlas.page pack073 values073 = true := by native_decide
theorem paid073 : Approved.{u} values073 :=
  obtain_all Price.Atlas.complete psd073 base073 projection073
#print axioms paid073
end L128.Bound23.Operator.Data
