import Operator.Apply

namespace L128.Bound23.Operator.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def pack068 : List Decomp := operatorData% "data/operator/D068.bin"
def values068 : List Quote := operatorQuote% "data/operator/Q068.bin"
theorem psd068 : pack068.all Decomp.test = true := by native_decide
theorem base068 : pack068.all (fun d => d.stencil.test) = true := by decide +kernel
theorem projection068 : confirms Price.Atlas.page pack068 values068 = true := by native_decide
theorem paid068 : Approved.{u} values068 :=
  obtain_all Price.Atlas.complete psd068 base068 projection068
#print axioms paid068
end L128.Bound23.Operator.Data
