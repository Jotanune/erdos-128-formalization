import Operator.Apply

namespace L128.Bound23.Operator.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def pack039 : List Decomp := operatorData% "data/operator/D039.bin"
def values039 : List Quote := operatorQuote% "data/operator/Q039.bin"
theorem psd039 : pack039.all Decomp.test = true := by native_decide
theorem base039 : pack039.all (fun d => d.stencil.test) = true := by decide +kernel
theorem projection039 : confirms Price.Atlas.page pack039 values039 = true := by native_decide
theorem paid039 : Approved.{u} values039 :=
  obtain_all Price.Atlas.complete psd039 base039 projection039
#print axioms paid039
end L128.Bound23.Operator.Data
