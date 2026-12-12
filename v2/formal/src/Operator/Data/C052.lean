import Operator.Apply

namespace L128.Bound23.Operator.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def pack052 : List Decomp := operatorData% "data/operator/D052.bin"
def values052 : List Quote := operatorQuote% "data/operator/Q052.bin"
theorem psd052 : pack052.all Decomp.test = true := by native_decide
theorem base052 : pack052.all (fun d => d.stencil.test) = true := by decide +kernel
theorem projection052 : confirms Price.Atlas.page pack052 values052 = true := by native_decide
theorem paid052 : Approved.{u} values052 :=
  obtain_all Price.Atlas.complete psd052 base052 projection052
#print axioms paid052
end L128.Bound23.Operator.Data
