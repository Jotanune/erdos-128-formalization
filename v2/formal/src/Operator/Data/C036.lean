import Operator.Apply

namespace L128.Bound23.Operator.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def pack036 : List Decomp := operatorData% "data/operator/D036.bin"
def values036 : List Quote := operatorQuote% "data/operator/Q036.bin"
theorem psd036 : pack036.all Decomp.test = true := by native_decide
theorem base036 : pack036.all (fun d => d.stencil.test) = true := by decide +kernel
theorem projection036 : confirms Price.Atlas.page pack036 values036 = true := by native_decide
theorem paid036 : Approved.{u} values036 :=
  obtain_all Price.Atlas.complete psd036 base036 projection036
#print axioms paid036
end L128.Bound23.Operator.Data
