import Operator.Apply

namespace L128.Bound23.Operator.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def pack017 : List Decomp := operatorData% "data/operator/D017.bin"
def values017 : List Quote := operatorQuote% "data/operator/Q017.bin"
theorem psd017 : pack017.all Decomp.test = true := by native_decide
theorem base017 : pack017.all (fun d => d.stencil.test) = true := by decide +kernel
theorem projection017 : confirms Price.Atlas.page pack017 values017 = true := by native_decide
theorem paid017 : Approved.{u} values017 :=
  obtain_all Price.Atlas.complete psd017 base017 projection017
#print axioms paid017
end L128.Bound23.Operator.Data
