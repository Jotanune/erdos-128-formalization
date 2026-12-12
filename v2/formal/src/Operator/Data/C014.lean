import Operator.Apply

namespace L128.Bound23.Operator.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def pack014 : List Decomp := operatorData% "data/operator/D014.bin"
def values014 : List Quote := operatorQuote% "data/operator/Q014.bin"
theorem psd014 : pack014.all Decomp.test = true := by native_decide
theorem base014 : pack014.all (fun d => d.stencil.test) = true := by decide +kernel
theorem projection014 : confirms Price.Atlas.page pack014 values014 = true := by native_decide
theorem paid014 : Approved.{u} values014 :=
  obtain_all Price.Atlas.complete psd014 base014 projection014
#print axioms paid014
end L128.Bound23.Operator.Data
