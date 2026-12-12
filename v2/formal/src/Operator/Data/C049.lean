import Operator.Apply

namespace L128.Bound23.Operator.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def pack049 : List Decomp := operatorData% "data/operator/D049.bin"
def values049 : List Quote := operatorQuote% "data/operator/Q049.bin"
theorem psd049 : pack049.all Decomp.test = true := by native_decide
theorem base049 : pack049.all (fun d => d.stencil.test) = true := by decide +kernel
theorem projection049 : confirms Price.Atlas.page pack049 values049 = true := by native_decide
theorem paid049 : Approved.{u} values049 :=
  obtain_all Price.Atlas.complete psd049 base049 projection049
#print axioms paid049
end L128.Bound23.Operator.Data
