import Operator.Apply

namespace L128.Bound23.Operator.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def pack085 : List Decomp := operatorData% "data/operator/D085.bin"
def values085 : List Quote := operatorQuote% "data/operator/Q085.bin"
theorem psd085 : pack085.all Decomp.test = true := by native_decide
theorem base085 : pack085.all (fun d => d.stencil.test) = true := by decide +kernel
theorem projection085 : confirms Price.Atlas.page pack085 values085 = true := by native_decide
theorem paid085 : Approved.{u} values085 :=
  obtain_all Price.Atlas.complete psd085 base085 projection085
#print axioms paid085
end L128.Bound23.Operator.Data
