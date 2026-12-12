import Operator.Apply

namespace L128.Bound23.Operator.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def pack064 : List Decomp := operatorData% "data/operator/D064.bin"
def values064 : List Quote := operatorQuote% "data/operator/Q064.bin"
theorem psd064 : pack064.all Decomp.test = true := by native_decide
theorem base064 : pack064.all (fun d => d.stencil.test) = true := by decide +kernel
theorem projection064 : confirms Price.Atlas.page pack064 values064 = true := by native_decide
theorem paid064 : Approved.{u} values064 :=
  obtain_all Price.Atlas.complete psd064 base064 projection064
#print axioms paid064
end L128.Bound23.Operator.Data
