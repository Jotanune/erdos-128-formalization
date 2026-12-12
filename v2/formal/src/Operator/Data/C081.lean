import Operator.Apply

namespace L128.Bound23.Operator.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def pack081 : List Decomp := operatorData% "data/operator/D081.bin"
def values081 : List Quote := operatorQuote% "data/operator/Q081.bin"
theorem psd081 : pack081.all Decomp.test = true := by native_decide
theorem base081 : pack081.all (fun d => d.stencil.test) = true := by decide +kernel
theorem projection081 : confirms Price.Atlas.page pack081 values081 = true := by native_decide
theorem paid081 : Approved.{u} values081 :=
  obtain_all Price.Atlas.complete psd081 base081 projection081
#print axioms paid081
end L128.Bound23.Operator.Data
