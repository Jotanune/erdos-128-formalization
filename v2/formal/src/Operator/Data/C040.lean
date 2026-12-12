import Operator.Apply

namespace L128.Bound23.Operator.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def pack040 : List Decomp := operatorData% "data/operator/D040.bin"
def values040 : List Quote := operatorQuote% "data/operator/Q040.bin"
theorem psd040 : pack040.all Decomp.test = true := by native_decide
theorem base040 : pack040.all (fun d => d.stencil.test) = true := by decide +kernel
theorem projection040 : confirms Price.Atlas.page pack040 values040 = true := by native_decide
theorem paid040 : Approved.{u} values040 :=
  obtain_all Price.Atlas.complete psd040 base040 projection040
#print axioms paid040
end L128.Bound23.Operator.Data
