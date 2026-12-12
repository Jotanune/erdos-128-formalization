import Operator.Apply

namespace L128.Bound23.Operator.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def pack045 : List Decomp := operatorData% "data/operator/D045.bin"
def values045 : List Quote := operatorQuote% "data/operator/Q045.bin"
theorem psd045 : pack045.all Decomp.test = true := by native_decide
theorem base045 : pack045.all (fun d => d.stencil.test) = true := by decide +kernel
theorem projection045 : confirms Price.Atlas.page pack045 values045 = true := by native_decide
theorem paid045 : Approved.{u} values045 :=
  obtain_all Price.Atlas.complete psd045 base045 projection045
#print axioms paid045
end L128.Bound23.Operator.Data
