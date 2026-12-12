import Operator.Apply

namespace L128.Bound23.Operator.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def pack030 : List Decomp := operatorData% "data/operator/D030.bin"
def values030 : List Quote := operatorQuote% "data/operator/Q030.bin"
theorem psd030 : pack030.all Decomp.test = true := by native_decide
theorem base030 : pack030.all (fun d => d.stencil.test) = true := by decide +kernel
theorem projection030 : confirms Price.Atlas.page pack030 values030 = true := by native_decide
theorem paid030 : Approved.{u} values030 :=
  obtain_all Price.Atlas.complete psd030 base030 projection030
#print axioms paid030
end L128.Bound23.Operator.Data
