import Operator.Apply

namespace L128.Bound23.Operator.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def pack015 : List Decomp := operatorData% "data/operator/D015.bin"
def values015 : List Quote := operatorQuote% "data/operator/Q015.bin"
theorem psd015 : pack015.all Decomp.test = true := by native_decide
theorem base015 : pack015.all (fun d => d.stencil.test) = true := by decide +kernel
theorem projection015 : confirms Price.Atlas.page pack015 values015 = true := by native_decide
theorem paid015 : Approved.{u} values015 :=
  obtain_all Price.Atlas.complete psd015 base015 projection015
#print axioms paid015
end L128.Bound23.Operator.Data
