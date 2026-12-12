import Operator.Apply

namespace L128.Bound23.Operator.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def pack080 : List Decomp := operatorData% "data/operator/D080.bin"
def values080 : List Quote := operatorQuote% "data/operator/Q080.bin"
theorem psd080 : pack080.all Decomp.test = true := by native_decide
theorem base080 : pack080.all (fun d => d.stencil.test) = true := by decide +kernel
theorem projection080 : confirms Price.Atlas.page pack080 values080 = true := by native_decide
theorem paid080 : Approved.{u} values080 :=
  obtain_all Price.Atlas.complete psd080 base080 projection080
#print axioms paid080
end L128.Bound23.Operator.Data
