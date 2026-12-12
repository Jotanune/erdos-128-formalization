import Operator.Apply

namespace L128.Bound23.Operator.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def pack078 : List Decomp := operatorData% "data/operator/D078.bin"
def values078 : List Quote := operatorQuote% "data/operator/Q078.bin"
theorem psd078 : pack078.all Decomp.test = true := by native_decide
theorem base078 : pack078.all (fun d => d.stencil.test) = true := by decide +kernel
theorem projection078 : confirms Price.Atlas.page pack078 values078 = true := by native_decide
theorem paid078 : Approved.{u} values078 :=
  obtain_all Price.Atlas.complete psd078 base078 projection078
#print axioms paid078
end L128.Bound23.Operator.Data
