import Operator.Apply

namespace L128.Bound23.Operator.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def pack003 : List Decomp := operatorData% "data/operator/D003.bin"
def values003 : List Quote := operatorQuote% "data/operator/Q003.bin"
theorem psd003 : pack003.all Decomp.test = true := by native_decide
theorem base003 : pack003.all (fun d => d.stencil.test) = true := by decide +kernel
theorem projection003 : confirms Price.Atlas.page pack003 values003 = true := by native_decide
theorem paid003 : Approved.{u} values003 :=
  obtain_all Price.Atlas.complete psd003 base003 projection003
#print axioms paid003
end L128.Bound23.Operator.Data
