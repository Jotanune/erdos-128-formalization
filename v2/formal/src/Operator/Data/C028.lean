import Operator.Apply

namespace L128.Bound23.Operator.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def pack028 : List Decomp := operatorData% "data/operator/D028.bin"
def values028 : List Quote := operatorQuote% "data/operator/Q028.bin"
theorem psd028 : pack028.all Decomp.test = true := by native_decide
theorem base028 : pack028.all (fun d => d.stencil.test) = true := by decide +kernel
theorem projection028 : confirms Price.Atlas.page pack028 values028 = true := by native_decide
theorem paid028 : Approved.{u} values028 :=
  obtain_all Price.Atlas.complete psd028 base028 projection028
#print axioms paid028
end L128.Bound23.Operator.Data
