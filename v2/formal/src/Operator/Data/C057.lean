import Operator.Apply

namespace L128.Bound23.Operator.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def pack057 : List Decomp := operatorData% "data/operator/D057.bin"
def values057 : List Quote := operatorQuote% "data/operator/Q057.bin"
theorem psd057 : pack057.all Decomp.test = true := by native_decide
theorem base057 : pack057.all (fun d => d.stencil.test) = true := by decide +kernel
theorem projection057 : confirms Price.Atlas.page pack057 values057 = true := by native_decide
theorem paid057 : Approved.{u} values057 :=
  obtain_all Price.Atlas.complete psd057 base057 projection057
#print axioms paid057
end L128.Bound23.Operator.Data
