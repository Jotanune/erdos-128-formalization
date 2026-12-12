import Operator.Apply

namespace L128.Bound23.Operator.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def pack086 : List Decomp := operatorData% "data/operator/D086.bin"
def values086 : List Quote := operatorQuote% "data/operator/Q086.bin"
theorem psd086 : pack086.all Decomp.test = true := by native_decide
theorem base086 : pack086.all (fun d => d.stencil.test) = true := by decide +kernel
theorem projection086 : confirms Price.Atlas.page pack086 values086 = true := by native_decide
theorem paid086 : Approved.{u} values086 :=
  obtain_all Price.Atlas.complete psd086 base086 projection086
#print axioms paid086
end L128.Bound23.Operator.Data
