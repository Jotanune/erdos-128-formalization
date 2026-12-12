import Operator.Apply

namespace L128.Bound23.Operator.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def pack038 : List Decomp := operatorData% "data/operator/D038.bin"
def values038 : List Quote := operatorQuote% "data/operator/Q038.bin"
theorem psd038 : pack038.all Decomp.test = true := by native_decide
theorem base038 : pack038.all (fun d => d.stencil.test) = true := by decide +kernel
theorem projection038 : confirms Price.Atlas.page pack038 values038 = true := by native_decide
theorem paid038 : Approved.{u} values038 :=
  obtain_all Price.Atlas.complete psd038 base038 projection038
#print axioms paid038
end L128.Bound23.Operator.Data
