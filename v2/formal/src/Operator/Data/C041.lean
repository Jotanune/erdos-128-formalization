import Operator.Apply

namespace L128.Bound23.Operator.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def pack041 : List Decomp := operatorData% "data/operator/D041.bin"
def values041 : List Quote := operatorQuote% "data/operator/Q041.bin"
theorem psd041 : pack041.all Decomp.test = true := by native_decide
theorem base041 : pack041.all (fun d => d.stencil.test) = true := by decide +kernel
theorem projection041 : confirms Price.Atlas.page pack041 values041 = true := by native_decide
theorem paid041 : Approved.{u} values041 :=
  obtain_all Price.Atlas.complete psd041 base041 projection041
#print axioms paid041
end L128.Bound23.Operator.Data
