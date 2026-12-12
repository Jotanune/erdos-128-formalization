import Operator.Apply

namespace L128.Bound23.Operator.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def pack018 : List Decomp := operatorData% "data/operator/D018.bin"
def values018 : List Quote := operatorQuote% "data/operator/Q018.bin"
theorem psd018 : pack018.all Decomp.test = true := by native_decide
theorem base018 : pack018.all (fun d => d.stencil.test) = true := by decide +kernel
theorem projection018 : confirms Price.Atlas.page pack018 values018 = true := by native_decide
theorem paid018 : Approved.{u} values018 :=
  obtain_all Price.Atlas.complete psd018 base018 projection018
#print axioms paid018
end L128.Bound23.Operator.Data
