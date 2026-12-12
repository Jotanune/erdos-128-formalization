import Operator.Apply

namespace L128.Bound23.Operator.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def pack026 : List Decomp := operatorData% "data/operator/D026.bin"
def values026 : List Quote := operatorQuote% "data/operator/Q026.bin"
theorem psd026 : pack026.all Decomp.test = true := by native_decide
theorem base026 : pack026.all (fun d => d.stencil.test) = true := by decide +kernel
theorem projection026 : confirms Price.Atlas.page pack026 values026 = true := by native_decide
theorem paid026 : Approved.{u} values026 :=
  obtain_all Price.Atlas.complete psd026 base026 projection026
#print axioms paid026
end L128.Bound23.Operator.Data
