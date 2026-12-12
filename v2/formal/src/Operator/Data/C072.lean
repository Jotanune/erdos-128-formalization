import Operator.Apply

namespace L128.Bound23.Operator.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def pack072 : List Decomp := operatorData% "data/operator/D072.bin"
def values072 : List Quote := operatorQuote% "data/operator/Q072.bin"
theorem psd072 : pack072.all Decomp.test = true := by native_decide
theorem base072 : pack072.all (fun d => d.stencil.test) = true := by decide +kernel
theorem projection072 : confirms Price.Atlas.page pack072 values072 = true := by native_decide
theorem paid072 : Approved.{u} values072 :=
  obtain_all Price.Atlas.complete psd072 base072 projection072
#print axioms paid072
end L128.Bound23.Operator.Data
