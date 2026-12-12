import Operator.Apply

namespace L128.Bound23.Operator.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def pack046 : List Decomp := operatorData% "data/operator/D046.bin"
def values046 : List Quote := operatorQuote% "data/operator/Q046.bin"
theorem psd046 : pack046.all Decomp.test = true := by native_decide
theorem base046 : pack046.all (fun d => d.stencil.test) = true := by decide +kernel
theorem projection046 : confirms Price.Atlas.page pack046 values046 = true := by native_decide
theorem paid046 : Approved.{u} values046 :=
  obtain_all Price.Atlas.complete psd046 base046 projection046
#print axioms paid046
end L128.Bound23.Operator.Data
