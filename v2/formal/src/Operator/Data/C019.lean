import Operator.Apply

namespace L128.Bound23.Operator.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def pack019 : List Decomp := operatorData% "data/operator/D019.bin"
def values019 : List Quote := operatorQuote% "data/operator/Q019.bin"
theorem psd019 : pack019.all Decomp.test = true := by native_decide
theorem base019 : pack019.all (fun d => d.stencil.test) = true := by decide +kernel
theorem projection019 : confirms Price.Atlas.page pack019 values019 = true := by native_decide
theorem paid019 : Approved.{u} values019 :=
  obtain_all Price.Atlas.complete psd019 base019 projection019
#print axioms paid019
end L128.Bound23.Operator.Data
