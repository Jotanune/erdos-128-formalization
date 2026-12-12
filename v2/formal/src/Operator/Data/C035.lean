import Operator.Apply

namespace L128.Bound23.Operator.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def pack035 : List Decomp := operatorData% "data/operator/D035.bin"
def values035 : List Quote := operatorQuote% "data/operator/Q035.bin"
theorem psd035 : pack035.all Decomp.test = true := by native_decide
theorem base035 : pack035.all (fun d => d.stencil.test) = true := by decide +kernel
theorem projection035 : confirms Price.Atlas.page pack035 values035 = true := by native_decide
theorem paid035 : Approved.{u} values035 :=
  obtain_all Price.Atlas.complete psd035 base035 projection035
#print axioms paid035
end L128.Bound23.Operator.Data
