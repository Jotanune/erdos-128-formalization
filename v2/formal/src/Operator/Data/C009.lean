import Operator.Apply

namespace L128.Bound23.Operator.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def pack009 : List Decomp := operatorData% "data/operator/D009.bin"
def values009 : List Quote := operatorQuote% "data/operator/Q009.bin"
theorem psd009 : pack009.all Decomp.test = true := by native_decide
theorem base009 : pack009.all (fun d => d.stencil.test) = true := by decide +kernel
theorem projection009 : confirms Price.Atlas.page pack009 values009 = true := by native_decide
theorem paid009 : Approved.{u} values009 :=
  obtain_all Price.Atlas.complete psd009 base009 projection009
#print axioms paid009
end L128.Bound23.Operator.Data
