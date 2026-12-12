import Cubic.Check

namespace L128.Bound23.Cubic.Data
open Operator
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def chart018 : List Cubic.Rule := cubicData% "data/cubic/D018.bin"
def amount018 : List Quote := operatorQuote% "data/cubic/Q018.bin"
theorem tensors018 : chart018.all Cubic.Rule.test = true := by native_decide
theorem payment018 : Cubic.confirms Price.Atlas.page chart018 amount018 = true := by native_decide
theorem paid018 (bcl : Selection.Partitions.{u}) : Granted.{u} amount018 :=
  Cubic.obtain_all bcl Price.Atlas.complete tensors018 payment018
#print axioms tensors018
#print axioms payment018
#print axioms paid018
end L128.Bound23.Cubic.Data
