import Operator.Apply

namespace L128.Bound23.Operator.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def pack056 : List Decomp := operatorData% "data/operator/D056.bin"
def values056 : List Quote := operatorQuote% "data/operator/Q056.bin"
theorem psd056 : pack056.all Decomp.test = true := by native_decide
theorem base056 : pack056.all (fun d => d.stencil.test) = true := by decide +kernel
theorem projection056 : confirms Price.Atlas.page pack056 values056 = true := by native_decide
theorem paid056 : Approved.{u} values056 :=
  obtain_all Price.Atlas.complete psd056 base056 projection056
#print axioms paid056
end L128.Bound23.Operator.Data
