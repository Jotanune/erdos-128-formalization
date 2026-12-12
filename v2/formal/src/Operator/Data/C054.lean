import Operator.Apply

namespace L128.Bound23.Operator.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def pack054 : List Decomp := operatorData% "data/operator/D054.bin"
def values054 : List Quote := operatorQuote% "data/operator/Q054.bin"
theorem psd054 : pack054.all Decomp.test = true := by native_decide
theorem base054 : pack054.all (fun d => d.stencil.test) = true := by decide +kernel
theorem projection054 : confirms Price.Atlas.page pack054 values054 = true := by native_decide
theorem paid054 : Approved.{u} values054 :=
  obtain_all Price.Atlas.complete psd054 base054 projection054
#print axioms paid054
end L128.Bound23.Operator.Data
