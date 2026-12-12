import Operator.Apply

namespace L128.Bound23.Operator.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def pack069 : List Decomp := operatorData% "data/operator/D069.bin"
def values069 : List Quote := operatorQuote% "data/operator/Q069.bin"
theorem psd069 : pack069.all Decomp.test = true := by native_decide
theorem base069 : pack069.all (fun d => d.stencil.test) = true := by decide +kernel
theorem projection069 : confirms Price.Atlas.page pack069 values069 = true := by native_decide
theorem paid069 : Approved.{u} values069 :=
  obtain_all Price.Atlas.complete psd069 base069 projection069
#print axioms paid069
end L128.Bound23.Operator.Data
