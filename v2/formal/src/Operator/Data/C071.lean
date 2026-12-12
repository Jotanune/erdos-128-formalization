import Operator.Apply

namespace L128.Bound23.Operator.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def pack071 : List Decomp := operatorData% "data/operator/D071.bin"
def values071 : List Quote := operatorQuote% "data/operator/Q071.bin"
theorem psd071 : pack071.all Decomp.test = true := by native_decide
theorem base071 : pack071.all (fun d => d.stencil.test) = true := by decide +kernel
theorem projection071 : confirms Price.Atlas.page pack071 values071 = true := by native_decide
theorem paid071 : Approved.{u} values071 :=
  obtain_all Price.Atlas.complete psd071 base071 projection071
#print axioms paid071
end L128.Bound23.Operator.Data
