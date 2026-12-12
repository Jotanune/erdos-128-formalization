import Operator.Apply

namespace L128.Bound23.Operator.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def pack075 : List Decomp := operatorData% "data/operator/D075.bin"
def values075 : List Quote := operatorQuote% "data/operator/Q075.bin"
theorem psd075 : pack075.all Decomp.test = true := by native_decide
theorem base075 : pack075.all (fun d => d.stencil.test) = true := by decide +kernel
theorem projection075 : confirms Price.Atlas.page pack075 values075 = true := by native_decide
theorem paid075 : Approved.{u} values075 :=
  obtain_all Price.Atlas.complete psd075 base075 projection075
#print axioms paid075
end L128.Bound23.Operator.Data
