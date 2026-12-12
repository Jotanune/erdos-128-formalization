import Operator.Apply

namespace L128.Bound23.Operator.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def pack013 : List Decomp := operatorData% "data/operator/D013.bin"
def values013 : List Quote := operatorQuote% "data/operator/Q013.bin"
theorem psd013 : pack013.all Decomp.test = true := by native_decide
theorem base013 : pack013.all (fun d => d.stencil.test) = true := by decide +kernel
theorem projection013 : confirms Price.Atlas.page pack013 values013 = true := by native_decide
theorem paid013 : Approved.{u} values013 :=
  obtain_all Price.Atlas.complete psd013 base013 projection013
#print axioms paid013
end L128.Bound23.Operator.Data
