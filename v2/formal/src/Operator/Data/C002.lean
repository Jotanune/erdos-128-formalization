import Operator.Apply

namespace L128.Bound23.Operator.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def pack002 : List Decomp := operatorData% "data/operator/D002.bin"
def values002 : List Quote := operatorQuote% "data/operator/Q002.bin"
theorem psd002 : pack002.all Decomp.test = true := by native_decide
theorem base002 : pack002.all (fun d => d.stencil.test) = true := by decide +kernel
theorem projection002 : confirms Price.Atlas.page pack002 values002 = true := by native_decide
theorem paid002 : Approved.{u} values002 :=
  obtain_all Price.Atlas.complete psd002 base002 projection002
#print axioms paid002
end L128.Bound23.Operator.Data
