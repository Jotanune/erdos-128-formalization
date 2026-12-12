import Operator.Apply

namespace L128.Bound23.Operator.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def pack033 : List Decomp := operatorData% "data/operator/D033.bin"
def values033 : List Quote := operatorQuote% "data/operator/Q033.bin"
theorem psd033 : pack033.all Decomp.test = true := by native_decide
theorem base033 : pack033.all (fun d => d.stencil.test) = true := by decide +kernel
theorem projection033 : confirms Price.Atlas.page pack033 values033 = true := by native_decide
theorem paid033 : Approved.{u} values033 :=
  obtain_all Price.Atlas.complete psd033 base033 projection033
#print axioms paid033
end L128.Bound23.Operator.Data
