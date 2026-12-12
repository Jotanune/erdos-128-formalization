import Operator.Apply

namespace L128.Bound23.Operator.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def pack088 : List Decomp := operatorData% "data/operator/D088.bin"
def values088 : List Quote := operatorQuote% "data/operator/Q088.bin"
theorem psd088 : pack088.all Decomp.test = true := by native_decide
theorem base088 : pack088.all (fun d => d.stencil.test) = true := by decide +kernel
theorem projection088 : confirms Price.Atlas.page pack088 values088 = true := by native_decide
theorem paid088 : Approved.{u} values088 :=
  obtain_all Price.Atlas.complete psd088 base088 projection088
#print axioms paid088
end L128.Bound23.Operator.Data
