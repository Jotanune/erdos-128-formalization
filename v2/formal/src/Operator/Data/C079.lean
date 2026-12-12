import Operator.Apply

namespace L128.Bound23.Operator.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def pack079 : List Decomp := operatorData% "data/operator/D079.bin"
def values079 : List Quote := operatorQuote% "data/operator/Q079.bin"
theorem psd079 : pack079.all Decomp.test = true := by native_decide
theorem base079 : pack079.all (fun d => d.stencil.test) = true := by decide +kernel
theorem projection079 : confirms Price.Atlas.page pack079 values079 = true := by native_decide
theorem paid079 : Approved.{u} values079 :=
  obtain_all Price.Atlas.complete psd079 base079 projection079
#print axioms paid079
end L128.Bound23.Operator.Data
