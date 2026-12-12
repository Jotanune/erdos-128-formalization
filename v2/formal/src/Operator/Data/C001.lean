import Operator.Apply

namespace L128.Bound23.Operator.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def pack001 : List Decomp := operatorData% "data/operator/D001.bin"
def values001 : List Quote := operatorQuote% "data/operator/Q001.bin"
theorem psd001 : pack001.all Decomp.test = true := by native_decide
theorem base001 : pack001.all (fun d => d.stencil.test) = true := by decide +kernel
theorem projection001 : confirms Price.Atlas.page pack001 values001 = true := by native_decide
theorem paid001 : Approved.{u} values001 :=
  obtain_all Price.Atlas.complete psd001 base001 projection001
#print axioms paid001
end L128.Bound23.Operator.Data
