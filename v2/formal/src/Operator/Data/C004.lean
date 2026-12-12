import Operator.Apply

namespace L128.Bound23.Operator.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def pack004 : List Decomp := operatorData% "data/operator/D004.bin"
def values004 : List Quote := operatorQuote% "data/operator/Q004.bin"
theorem psd004 : pack004.all Decomp.test = true := by native_decide
theorem base004 : pack004.all (fun d => d.stencil.test) = true := by decide +kernel
theorem projection004 : confirms Price.Atlas.page pack004 values004 = true := by native_decide
theorem paid004 : Approved.{u} values004 :=
  obtain_all Price.Atlas.complete psd004 base004 projection004
#print axioms paid004
end L128.Bound23.Operator.Data
