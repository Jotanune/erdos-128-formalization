import Operator.Apply

namespace L128.Bound23.Operator.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def pack047 : List Decomp := operatorData% "data/operator/D047.bin"
def values047 : List Quote := operatorQuote% "data/operator/Q047.bin"
theorem psd047 : pack047.all Decomp.test = true := by native_decide
theorem base047 : pack047.all (fun d => d.stencil.test) = true := by decide +kernel
theorem projection047 : confirms Price.Atlas.page pack047 values047 = true := by native_decide
theorem paid047 : Approved.{u} values047 :=
  obtain_all Price.Atlas.complete psd047 base047 projection047
#print axioms paid047
end L128.Bound23.Operator.Data
