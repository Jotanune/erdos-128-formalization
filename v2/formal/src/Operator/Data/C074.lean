import Operator.Apply

namespace L128.Bound23.Operator.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def pack074 : List Decomp := operatorData% "data/operator/D074.bin"
def values074 : List Quote := operatorQuote% "data/operator/Q074.bin"
theorem psd074 : pack074.all Decomp.test = true := by native_decide
theorem base074 : pack074.all (fun d => d.stencil.test) = true := by decide +kernel
theorem projection074 : confirms Price.Atlas.page pack074 values074 = true := by native_decide
theorem paid074 : Approved.{u} values074 :=
  obtain_all Price.Atlas.complete psd074 base074 projection074
#print axioms paid074
end L128.Bound23.Operator.Data
