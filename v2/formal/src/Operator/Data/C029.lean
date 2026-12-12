import Operator.Apply

namespace L128.Bound23.Operator.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def pack029 : List Decomp := operatorData% "data/operator/D029.bin"
def values029 : List Quote := operatorQuote% "data/operator/Q029.bin"
theorem psd029 : pack029.all Decomp.test = true := by native_decide
theorem base029 : pack029.all (fun d => d.stencil.test) = true := by decide +kernel
theorem projection029 : confirms Price.Atlas.page pack029 values029 = true := by native_decide
theorem paid029 : Approved.{u} values029 :=
  obtain_all Price.Atlas.complete psd029 base029 projection029
#print axioms paid029
end L128.Bound23.Operator.Data
