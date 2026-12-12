import Operator.Apply

namespace L128.Bound23.Operator.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def pack065 : List Decomp := operatorData% "data/operator/D065.bin"
def values065 : List Quote := operatorQuote% "data/operator/Q065.bin"
theorem psd065 : pack065.all Decomp.test = true := by native_decide
theorem base065 : pack065.all (fun d => d.stencil.test) = true := by decide +kernel
theorem projection065 : confirms Price.Atlas.page pack065 values065 = true := by native_decide
theorem paid065 : Approved.{u} values065 :=
  obtain_all Price.Atlas.complete psd065 base065 projection065
#print axioms paid065
end L128.Bound23.Operator.Data
