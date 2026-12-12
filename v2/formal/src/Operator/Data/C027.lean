import Operator.Apply

namespace L128.Bound23.Operator.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def pack027 : List Decomp := operatorData% "data/operator/D027.bin"
def values027 : List Quote := operatorQuote% "data/operator/Q027.bin"
theorem psd027 : pack027.all Decomp.test = true := by native_decide
theorem base027 : pack027.all (fun d => d.stencil.test) = true := by decide +kernel
theorem projection027 : confirms Price.Atlas.page pack027 values027 = true := by native_decide
theorem paid027 : Approved.{u} values027 :=
  obtain_all Price.Atlas.complete psd027 base027 projection027
#print axioms paid027
end L128.Bound23.Operator.Data
