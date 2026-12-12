import Operator.Apply

namespace L128.Bound23.Operator.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def pack048 : List Decomp := operatorData% "data/operator/D048.bin"
def values048 : List Quote := operatorQuote% "data/operator/Q048.bin"
theorem psd048 : pack048.all Decomp.test = true := by native_decide
theorem base048 : pack048.all (fun d => d.stencil.test) = true := by decide +kernel
theorem projection048 : confirms Price.Atlas.page pack048 values048 = true := by native_decide
theorem paid048 : Approved.{u} values048 :=
  obtain_all Price.Atlas.complete psd048 base048 projection048
#print axioms paid048
end L128.Bound23.Operator.Data
