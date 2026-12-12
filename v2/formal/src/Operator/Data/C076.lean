import Operator.Apply

namespace L128.Bound23.Operator.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def pack076 : List Decomp := operatorData% "data/operator/D076.bin"
def values076 : List Quote := operatorQuote% "data/operator/Q076.bin"
theorem psd076 : pack076.all Decomp.test = true := by native_decide
theorem base076 : pack076.all (fun d => d.stencil.test) = true := by decide +kernel
theorem projection076 : confirms Price.Atlas.page pack076 values076 = true := by native_decide
theorem paid076 : Approved.{u} values076 :=
  obtain_all Price.Atlas.complete psd076 base076 projection076
#print axioms paid076
end L128.Bound23.Operator.Data
