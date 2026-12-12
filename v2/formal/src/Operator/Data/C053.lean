import Operator.Apply

namespace L128.Bound23.Operator.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def pack053 : List Decomp := operatorData% "data/operator/D053.bin"
def values053 : List Quote := operatorQuote% "data/operator/Q053.bin"
theorem psd053 : pack053.all Decomp.test = true := by native_decide
theorem base053 : pack053.all (fun d => d.stencil.test) = true := by decide +kernel
theorem projection053 : confirms Price.Atlas.page pack053 values053 = true := by native_decide
theorem paid053 : Approved.{u} values053 :=
  obtain_all Price.Atlas.complete psd053 base053 projection053
#print axioms paid053
end L128.Bound23.Operator.Data
