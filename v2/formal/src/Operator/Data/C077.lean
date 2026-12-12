import Operator.Apply

namespace L128.Bound23.Operator.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def pack077 : List Decomp := operatorData% "data/operator/D077.bin"
def values077 : List Quote := operatorQuote% "data/operator/Q077.bin"
theorem psd077 : pack077.all Decomp.test = true := by native_decide
theorem base077 : pack077.all (fun d => d.stencil.test) = true := by decide +kernel
theorem projection077 : confirms Price.Atlas.page pack077 values077 = true := by native_decide
theorem paid077 : Approved.{u} values077 :=
  obtain_all Price.Atlas.complete psd077 base077 projection077
#print axioms paid077
end L128.Bound23.Operator.Data
