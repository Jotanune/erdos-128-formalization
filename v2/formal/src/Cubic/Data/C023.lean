import Cubic.Check

namespace L128.Bound23.Cubic.Data
open Operator
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def chart023 : List Cubic.Rule := cubicData% "data/cubic/D023.bin"
def amount023 : List Quote := operatorQuote% "data/cubic/Q023.bin"
theorem tensors023 : chart023.all Cubic.Rule.test = true := by native_decide
theorem payment023 : Cubic.confirms Price.Atlas.page chart023 amount023 = true := by native_decide
theorem paid023 (bcl : Selection.Partitions.{u}) : Granted.{u} amount023 :=
  Cubic.obtain_all bcl Price.Atlas.complete tensors023 payment023
#print axioms tensors023
#print axioms payment023
#print axioms paid023
end L128.Bound23.Cubic.Data
