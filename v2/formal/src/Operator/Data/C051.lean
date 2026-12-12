import Operator.Apply

namespace L128.Bound23.Operator.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def pack051 : List Decomp := operatorData% "data/operator/D051.bin"
def values051 : List Quote := operatorQuote% "data/operator/Q051.bin"
theorem psd051 : pack051.all Decomp.test = true := by native_decide
theorem base051 : pack051.all (fun d => d.stencil.test) = true := by decide +kernel
theorem projection051 : confirms Price.Atlas.page pack051 values051 = true := by native_decide
theorem paid051 : Approved.{u} values051 :=
  obtain_all Price.Atlas.complete psd051 base051 projection051
#print axioms paid051
end L128.Bound23.Operator.Data
