import Operator.Apply

namespace L128.Bound23.Operator.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def pack034 : List Decomp := operatorData% "data/operator/D034.bin"
def values034 : List Quote := operatorQuote% "data/operator/Q034.bin"
theorem psd034 : pack034.all Decomp.test = true := by native_decide
theorem base034 : pack034.all (fun d => d.stencil.test) = true := by decide +kernel
theorem projection034 : confirms Price.Atlas.page pack034 values034 = true := by native_decide
theorem paid034 : Approved.{u} values034 :=
  obtain_all Price.Atlas.complete psd034 base034 projection034
#print axioms paid034
end L128.Bound23.Operator.Data
