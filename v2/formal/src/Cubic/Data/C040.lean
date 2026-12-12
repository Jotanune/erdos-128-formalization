import Cubic.Check

namespace L128.Bound23.Cubic.Data
open Operator
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def chart040 : List Cubic.Rule := cubicData% "data/cubic/D040.bin"
def amount040 : List Quote := operatorQuote% "data/cubic/Q040.bin"
theorem tensors040 : chart040.all Cubic.Rule.test = true := by native_decide
theorem payment040 : Cubic.confirms Price.Atlas.page chart040 amount040 = true := by native_decide
theorem paid040 (bcl : Selection.Partitions.{u}) : Granted.{u} amount040 :=
  Cubic.obtain_all bcl Price.Atlas.complete tensors040 payment040
#print axioms tensors040
#print axioms payment040
#print axioms paid040
end L128.Bound23.Cubic.Data
