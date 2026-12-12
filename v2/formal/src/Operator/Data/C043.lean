import Operator.Apply

namespace L128.Bound23.Operator.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def pack043 : List Decomp := operatorData% "data/operator/D043.bin"
def values043 : List Quote := operatorQuote% "data/operator/Q043.bin"
theorem psd043 : pack043.all Decomp.test = true := by native_decide
theorem base043 : pack043.all (fun d => d.stencil.test) = true := by decide +kernel
theorem projection043 : confirms Price.Atlas.page pack043 values043 = true := by native_decide
theorem paid043 : Approved.{u} values043 :=
  obtain_all Price.Atlas.complete psd043 base043 projection043
#print axioms paid043
end L128.Bound23.Operator.Data
