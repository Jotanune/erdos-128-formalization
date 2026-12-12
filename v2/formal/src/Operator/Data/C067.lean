import Operator.Apply

namespace L128.Bound23.Operator.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def pack067 : List Decomp := operatorData% "data/operator/D067.bin"
def values067 : List Quote := operatorQuote% "data/operator/Q067.bin"
theorem psd067 : pack067.all Decomp.test = true := by native_decide
theorem base067 : pack067.all (fun d => d.stencil.test) = true := by decide +kernel
theorem projection067 : confirms Price.Atlas.page pack067 values067 = true := by native_decide
theorem paid067 : Approved.{u} values067 :=
  obtain_all Price.Atlas.complete psd067 base067 projection067
#print axioms paid067
end L128.Bound23.Operator.Data
