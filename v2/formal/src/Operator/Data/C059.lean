import Operator.Apply

namespace L128.Bound23.Operator.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def pack059 : List Decomp := operatorData% "data/operator/D059.bin"
def values059 : List Quote := operatorQuote% "data/operator/Q059.bin"
theorem psd059 : pack059.all Decomp.test = true := by native_decide
theorem base059 : pack059.all (fun d => d.stencil.test) = true := by decide +kernel
theorem projection059 : confirms Price.Atlas.page pack059 values059 = true := by native_decide
theorem paid059 : Approved.{u} values059 :=
  obtain_all Price.Atlas.complete psd059 base059 projection059
#print axioms paid059
end L128.Bound23.Operator.Data
