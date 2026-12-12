import Operator.Apply

namespace L128.Bound23.Operator.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def pack044 : List Decomp := operatorData% "data/operator/D044.bin"
def values044 : List Quote := operatorQuote% "data/operator/Q044.bin"
theorem psd044 : pack044.all Decomp.test = true := by native_decide
theorem base044 : pack044.all (fun d => d.stencil.test) = true := by decide +kernel
theorem projection044 : confirms Price.Atlas.page pack044 values044 = true := by native_decide
theorem paid044 : Approved.{u} values044 :=
  obtain_all Price.Atlas.complete psd044 base044 projection044
#print axioms paid044
end L128.Bound23.Operator.Data
