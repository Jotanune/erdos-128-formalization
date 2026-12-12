import Operator.Apply

namespace L128.Bound23.Operator.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def pack037 : List Decomp := operatorData% "data/operator/D037.bin"
def values037 : List Quote := operatorQuote% "data/operator/Q037.bin"
theorem psd037 : pack037.all Decomp.test = true := by native_decide
theorem base037 : pack037.all (fun d => d.stencil.test) = true := by decide +kernel
theorem projection037 : confirms Price.Atlas.page pack037 values037 = true := by native_decide
theorem paid037 : Approved.{u} values037 :=
  obtain_all Price.Atlas.complete psd037 base037 projection037
#print axioms paid037
end L128.Bound23.Operator.Data
