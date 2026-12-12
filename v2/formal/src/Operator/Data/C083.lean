import Operator.Apply

namespace L128.Bound23.Operator.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def pack083 : List Decomp := operatorData% "data/operator/D083.bin"
def values083 : List Quote := operatorQuote% "data/operator/Q083.bin"
theorem psd083 : pack083.all Decomp.test = true := by native_decide
theorem base083 : pack083.all (fun d => d.stencil.test) = true := by decide +kernel
theorem projection083 : confirms Price.Atlas.page pack083 values083 = true := by native_decide
theorem paid083 : Approved.{u} values083 :=
  obtain_all Price.Atlas.complete psd083 base083 projection083
#print axioms paid083
end L128.Bound23.Operator.Data
