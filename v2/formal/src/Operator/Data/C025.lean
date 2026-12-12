import Operator.Apply

namespace L128.Bound23.Operator.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def pack025 : List Decomp := operatorData% "data/operator/D025.bin"
def values025 : List Quote := operatorQuote% "data/operator/Q025.bin"
theorem psd025 : pack025.all Decomp.test = true := by native_decide
theorem base025 : pack025.all (fun d => d.stencil.test) = true := by decide +kernel
theorem projection025 : confirms Price.Atlas.page pack025 values025 = true := by native_decide
theorem paid025 : Approved.{u} values025 :=
  obtain_all Price.Atlas.complete psd025 base025 projection025
#print axioms paid025
end L128.Bound23.Operator.Data
