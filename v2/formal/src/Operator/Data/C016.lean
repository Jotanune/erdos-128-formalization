import Operator.Apply

namespace L128.Bound23.Operator.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def pack016 : List Decomp := operatorData% "data/operator/D016.bin"
def values016 : List Quote := operatorQuote% "data/operator/Q016.bin"
theorem psd016 : pack016.all Decomp.test = true := by native_decide
theorem base016 : pack016.all (fun d => d.stencil.test) = true := by decide +kernel
theorem projection016 : confirms Price.Atlas.page pack016 values016 = true := by native_decide
theorem paid016 : Approved.{u} values016 :=
  obtain_all Price.Atlas.complete psd016 base016 projection016
#print axioms paid016
end L128.Bound23.Operator.Data
