import Operator.Apply

namespace L128.Bound23.Operator.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def pack010 : List Decomp := operatorData% "data/operator/D010.bin"
def values010 : List Quote := operatorQuote% "data/operator/Q010.bin"
theorem psd010 : pack010.all Decomp.test = true := by native_decide
theorem base010 : pack010.all (fun d => d.stencil.test) = true := by decide +kernel
theorem projection010 : confirms Price.Atlas.page pack010 values010 = true := by native_decide
theorem paid010 : Approved.{u} values010 :=
  obtain_all Price.Atlas.complete psd010 base010 projection010
#print axioms paid010
end L128.Bound23.Operator.Data
