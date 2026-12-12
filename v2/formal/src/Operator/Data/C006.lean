import Operator.Apply

namespace L128.Bound23.Operator.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def pack006 : List Decomp := operatorData% "data/operator/D006.bin"
def values006 : List Quote := operatorQuote% "data/operator/Q006.bin"
theorem psd006 : pack006.all Decomp.test = true := by native_decide
theorem base006 : pack006.all (fun d => d.stencil.test) = true := by decide +kernel
theorem projection006 : confirms Price.Atlas.page pack006 values006 = true := by native_decide
theorem paid006 : Approved.{u} values006 :=
  obtain_all Price.Atlas.complete psd006 base006 projection006
#print axioms paid006
end L128.Bound23.Operator.Data
