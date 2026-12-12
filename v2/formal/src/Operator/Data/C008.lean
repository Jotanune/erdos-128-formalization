import Operator.Apply

namespace L128.Bound23.Operator.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def pack008 : List Decomp := operatorData% "data/operator/D008.bin"
def values008 : List Quote := operatorQuote% "data/operator/Q008.bin"
theorem psd008 : pack008.all Decomp.test = true := by native_decide
theorem base008 : pack008.all (fun d => d.stencil.test) = true := by decide +kernel
theorem projection008 : confirms Price.Atlas.page pack008 values008 = true := by native_decide
theorem paid008 : Approved.{u} values008 :=
  obtain_all Price.Atlas.complete psd008 base008 projection008
#print axioms paid008
end L128.Bound23.Operator.Data
