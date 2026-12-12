import Operator.Apply

namespace L128.Bound23.Operator.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def pack084 : List Decomp := operatorData% "data/operator/D084.bin"
def values084 : List Quote := operatorQuote% "data/operator/Q084.bin"
theorem psd084 : pack084.all Decomp.test = true := by native_decide
theorem base084 : pack084.all (fun d => d.stencil.test) = true := by decide +kernel
theorem projection084 : confirms Price.Atlas.page pack084 values084 = true := by native_decide
theorem paid084 : Approved.{u} values084 :=
  obtain_all Price.Atlas.complete psd084 base084 projection084
#print axioms paid084
end L128.Bound23.Operator.Data
