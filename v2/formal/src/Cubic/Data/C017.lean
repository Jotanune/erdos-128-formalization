import Cubic.Check

namespace L128.Bound23.Cubic.Data
open Operator
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def chart017 : List Cubic.Rule := cubicData% "data/cubic/D017.bin"
def amount017 : List Quote := operatorQuote% "data/cubic/Q017.bin"
theorem tensors017 : chart017.all Cubic.Rule.test = true := by native_decide
theorem payment017 : Cubic.confirms Price.Atlas.page chart017 amount017 = true := by native_decide
theorem paid017 (bcl : Selection.Partitions.{u}) : Granted.{u} amount017 :=
  Cubic.obtain_all bcl Price.Atlas.complete tensors017 payment017
#print axioms tensors017
#print axioms payment017
#print axioms paid017
end L128.Bound23.Cubic.Data
