import Operator.Apply

namespace L128.Bound23.Operator.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def pack070 : List Decomp := operatorData% "data/operator/D070.bin"
def values070 : List Quote := operatorQuote% "data/operator/Q070.bin"
theorem psd070 : pack070.all Decomp.test = true := by native_decide
theorem base070 : pack070.all (fun d => d.stencil.test) = true := by decide +kernel
theorem projection070 : confirms Price.Atlas.page pack070 values070 = true := by native_decide
theorem paid070 : Approved.{u} values070 :=
  obtain_all Price.Atlas.complete psd070 base070 projection070
#print axioms paid070
end L128.Bound23.Operator.Data
