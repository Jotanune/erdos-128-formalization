import Operator.Apply

namespace L128.Bound23.Operator.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def pack011 : List Decomp := operatorData% "data/operator/D011.bin"
def values011 : List Quote := operatorQuote% "data/operator/Q011.bin"
theorem psd011 : pack011.all Decomp.test = true := by native_decide
theorem base011 : pack011.all (fun d => d.stencil.test) = true := by decide +kernel
theorem projection011 : confirms Price.Atlas.page pack011 values011 = true := by native_decide
theorem paid011 : Approved.{u} values011 :=
  obtain_all Price.Atlas.complete psd011 base011 projection011
#print axioms paid011
end L128.Bound23.Operator.Data
