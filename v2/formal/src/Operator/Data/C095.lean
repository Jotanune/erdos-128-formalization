import Operator.Apply

namespace L128.Bound23.Operator.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def pack095 : List Decomp := operatorData% "data/operator/D095.bin"
def values095 : List Quote := operatorQuote% "data/operator/Q095.bin"
theorem psd095 : pack095.all Decomp.test = true := by native_decide
theorem base095 : pack095.all (fun d => d.stencil.test) = true := by decide +kernel
theorem projection095 : confirms Price.Atlas.page pack095 values095 = true := by native_decide
theorem paid095 : Approved.{u} values095 :=
  obtain_all Price.Atlas.complete psd095 base095 projection095
#print axioms paid095
end L128.Bound23.Operator.Data
