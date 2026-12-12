import Operator.Apply

namespace L128.Bound23.Operator.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def pack066 : List Decomp := operatorData% "data/operator/D066.bin"
def values066 : List Quote := operatorQuote% "data/operator/Q066.bin"
theorem psd066 : pack066.all Decomp.test = true := by native_decide
theorem base066 : pack066.all (fun d => d.stencil.test) = true := by decide +kernel
theorem projection066 : confirms Price.Atlas.page pack066 values066 = true := by native_decide
theorem paid066 : Approved.{u} values066 :=
  obtain_all Price.Atlas.complete psd066 base066 projection066
#print axioms paid066
end L128.Bound23.Operator.Data
