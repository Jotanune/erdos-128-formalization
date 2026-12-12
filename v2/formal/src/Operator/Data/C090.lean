import Operator.Apply

namespace L128.Bound23.Operator.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def pack090 : List Decomp := operatorData% "data/operator/D090.bin"
def values090 : List Quote := operatorQuote% "data/operator/Q090.bin"
theorem psd090 : pack090.all Decomp.test = true := by native_decide
theorem base090 : pack090.all (fun d => d.stencil.test) = true := by decide +kernel
theorem projection090 : confirms Price.Atlas.page pack090 values090 = true := by native_decide
theorem paid090 : Approved.{u} values090 :=
  obtain_all Price.Atlas.complete psd090 base090 projection090
#print axioms paid090
end L128.Bound23.Operator.Data
