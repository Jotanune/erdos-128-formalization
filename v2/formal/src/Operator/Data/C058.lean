import Operator.Apply

namespace L128.Bound23.Operator.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def pack058 : List Decomp := operatorData% "data/operator/D058.bin"
def values058 : List Quote := operatorQuote% "data/operator/Q058.bin"
theorem psd058 : pack058.all Decomp.test = true := by native_decide
theorem base058 : pack058.all (fun d => d.stencil.test) = true := by decide +kernel
theorem projection058 : confirms Price.Atlas.page pack058 values058 = true := by native_decide
theorem paid058 : Approved.{u} values058 :=
  obtain_all Price.Atlas.complete psd058 base058 projection058
#print axioms paid058
end L128.Bound23.Operator.Data
