import Operator.Apply

namespace L128.Bound23.Operator.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def pack050 : List Decomp := operatorData% "data/operator/D050.bin"
def values050 : List Quote := operatorQuote% "data/operator/Q050.bin"
theorem psd050 : pack050.all Decomp.test = true := by native_decide
theorem base050 : pack050.all (fun d => d.stencil.test) = true := by decide +kernel
theorem projection050 : confirms Price.Atlas.page pack050 values050 = true := by native_decide
theorem paid050 : Approved.{u} values050 :=
  obtain_all Price.Atlas.complete psd050 base050 projection050
#print axioms paid050
end L128.Bound23.Operator.Data
