import Operator.Apply

namespace L128.Bound23.Operator.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def pack092 : List Decomp := operatorData% "data/operator/D092.bin"
def values092 : List Quote := operatorQuote% "data/operator/Q092.bin"
theorem psd092 : pack092.all Decomp.test = true := by native_decide
theorem base092 : pack092.all (fun d => d.stencil.test) = true := by decide +kernel
theorem projection092 : confirms Price.Atlas.page pack092 values092 = true := by native_decide
theorem paid092 : Approved.{u} values092 :=
  obtain_all Price.Atlas.complete psd092 base092 projection092
#print axioms paid092
end L128.Bound23.Operator.Data
