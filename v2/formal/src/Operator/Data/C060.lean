import Operator.Apply

namespace L128.Bound23.Operator.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def pack060 : List Decomp := operatorData% "data/operator/D060.bin"
def values060 : List Quote := operatorQuote% "data/operator/Q060.bin"
theorem psd060 : pack060.all Decomp.test = true := by native_decide
theorem base060 : pack060.all (fun d => d.stencil.test) = true := by decide +kernel
theorem projection060 : confirms Price.Atlas.page pack060 values060 = true := by native_decide
theorem paid060 : Approved.{u} values060 :=
  obtain_all Price.Atlas.complete psd060 base060 projection060
#print axioms paid060
end L128.Bound23.Operator.Data
