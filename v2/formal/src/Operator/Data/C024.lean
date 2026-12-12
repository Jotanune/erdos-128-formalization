import Operator.Apply

namespace L128.Bound23.Operator.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def pack024 : List Decomp := operatorData% "data/operator/D024.bin"
def values024 : List Quote := operatorQuote% "data/operator/Q024.bin"
theorem psd024 : pack024.all Decomp.test = true := by native_decide
theorem base024 : pack024.all (fun d => d.stencil.test) = true := by decide +kernel
theorem projection024 : confirms Price.Atlas.page pack024 values024 = true := by native_decide
theorem paid024 : Approved.{u} values024 :=
  obtain_all Price.Atlas.complete psd024 base024 projection024
#print axioms paid024
end L128.Bound23.Operator.Data
