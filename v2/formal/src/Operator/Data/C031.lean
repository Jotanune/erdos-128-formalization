import Operator.Apply

namespace L128.Bound23.Operator.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def pack031 : List Decomp := operatorData% "data/operator/D031.bin"
def values031 : List Quote := operatorQuote% "data/operator/Q031.bin"
theorem psd031 : pack031.all Decomp.test = true := by native_decide
theorem base031 : pack031.all (fun d => d.stencil.test) = true := by decide +kernel
theorem projection031 : confirms Price.Atlas.page pack031 values031 = true := by native_decide
theorem paid031 : Approved.{u} values031 :=
  obtain_all Price.Atlas.complete psd031 base031 projection031
#print axioms paid031
end L128.Bound23.Operator.Data
