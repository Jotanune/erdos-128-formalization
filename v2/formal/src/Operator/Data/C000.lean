import Operator.Apply

namespace L128.Bound23.Operator.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def pack000 : List Decomp := operatorData% "data/operator/D000.bin"
def values000 : List Quote := operatorQuote% "data/operator/Q000.bin"
theorem psd000 : pack000.all Decomp.test = true := by native_decide
theorem base000 : pack000.all (fun d => d.stencil.test) = true := by decide +kernel
theorem projection000 : confirms Price.Atlas.page pack000 values000 = true := by native_decide
theorem paid000 : Approved.{u} values000 :=
  obtain_all Price.Atlas.complete psd000 base000 projection000
#print axioms paid000
end L128.Bound23.Operator.Data
