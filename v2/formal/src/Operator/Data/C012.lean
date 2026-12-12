import Operator.Apply

namespace L128.Bound23.Operator.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def pack012 : List Decomp := operatorData% "data/operator/D012.bin"
def values012 : List Quote := operatorQuote% "data/operator/Q012.bin"
theorem psd012 : pack012.all Decomp.test = true := by native_decide
theorem base012 : pack012.all (fun d => d.stencil.test) = true := by decide +kernel
theorem projection012 : confirms Price.Atlas.page pack012 values012 = true := by native_decide
theorem paid012 : Approved.{u} values012 :=
  obtain_all Price.Atlas.complete psd012 base012 projection012
#print axioms paid012
end L128.Bound23.Operator.Data
