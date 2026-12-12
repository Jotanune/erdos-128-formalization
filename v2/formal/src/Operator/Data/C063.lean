import Operator.Apply

namespace L128.Bound23.Operator.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def pack063 : List Decomp := operatorData% "data/operator/D063.bin"
def values063 : List Quote := operatorQuote% "data/operator/Q063.bin"
theorem psd063 : pack063.all Decomp.test = true := by native_decide
theorem base063 : pack063.all (fun d => d.stencil.test) = true := by decide +kernel
theorem projection063 : confirms Price.Atlas.page pack063 values063 = true := by native_decide
theorem paid063 : Approved.{u} values063 :=
  obtain_all Price.Atlas.complete psd063 base063 projection063
#print axioms paid063
end L128.Bound23.Operator.Data
