import Operator.Apply

namespace L128.Bound23.Operator.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def pack062 : List Decomp := operatorData% "data/operator/D062.bin"
def values062 : List Quote := operatorQuote% "data/operator/Q062.bin"
theorem psd062 : pack062.all Decomp.test = true := by native_decide
theorem base062 : pack062.all (fun d => d.stencil.test) = true := by decide +kernel
theorem projection062 : confirms Price.Atlas.page pack062 values062 = true := by native_decide
theorem paid062 : Approved.{u} values062 :=
  obtain_all Price.Atlas.complete psd062 base062 projection062
#print axioms paid062
end L128.Bound23.Operator.Data
