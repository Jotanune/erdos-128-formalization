import Operator.Apply

namespace L128.Bound23.Operator.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def pack096 : List Decomp := operatorData% "data/operator/D096.bin"
def values096 : List Quote := operatorQuote% "data/operator/Q096.bin"
theorem psd096 : pack096.all Decomp.test = true := by native_decide
theorem base096 : pack096.all (fun d => d.stencil.test) = true := by decide +kernel
theorem projection096 : confirms Price.Atlas.page pack096 values096 = true := by native_decide
theorem paid096 : Approved.{u} values096 :=
  obtain_all Price.Atlas.complete psd096 base096 projection096
#print axioms paid096
end L128.Bound23.Operator.Data
