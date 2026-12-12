import Operator.Apply

namespace L128.Bound23.Operator.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def pack007 : List Decomp := operatorData% "data/operator/D007.bin"
def values007 : List Quote := operatorQuote% "data/operator/Q007.bin"
theorem psd007 : pack007.all Decomp.test = true := by native_decide
theorem base007 : pack007.all (fun d => d.stencil.test) = true := by decide +kernel
theorem projection007 : confirms Price.Atlas.page pack007 values007 = true := by native_decide
theorem paid007 : Approved.{u} values007 :=
  obtain_all Price.Atlas.complete psd007 base007 projection007
#print axioms paid007
end L128.Bound23.Operator.Data
