import Operator.Apply

namespace L128.Bound23.Operator.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def pack094 : List Decomp := operatorData% "data/operator/D094.bin"
def values094 : List Quote := operatorQuote% "data/operator/Q094.bin"
theorem psd094 : pack094.all Decomp.test = true := by native_decide
theorem base094 : pack094.all (fun d => d.stencil.test) = true := by decide +kernel
theorem projection094 : confirms Price.Atlas.page pack094 values094 = true := by native_decide
theorem paid094 : Approved.{u} values094 :=
  obtain_all Price.Atlas.complete psd094 base094 projection094
#print axioms paid094
end L128.Bound23.Operator.Data
