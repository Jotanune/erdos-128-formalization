import Operator.Apply

namespace L128.Bound23.Operator.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def pack005 : List Decomp := operatorData% "data/operator/D005.bin"
def values005 : List Quote := operatorQuote% "data/operator/Q005.bin"
theorem psd005 : pack005.all Decomp.test = true := by native_decide
theorem base005 : pack005.all (fun d => d.stencil.test) = true := by decide +kernel
theorem projection005 : confirms Price.Atlas.page pack005 values005 = true := by native_decide
theorem paid005 : Approved.{u} values005 :=
  obtain_all Price.Atlas.complete psd005 base005 projection005
#print axioms paid005
end L128.Bound23.Operator.Data
