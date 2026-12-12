import Cubic.Check

namespace L128.Bound23.Cubic.Data
open Operator
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def chart041 : List Cubic.Rule := cubicData% "data/cubic/D041.bin"
def amount041 : List Quote := operatorQuote% "data/cubic/Q041.bin"
theorem tensors041 : chart041.all Cubic.Rule.test = true := by native_decide
theorem payment041 : Cubic.confirms Price.Atlas.page chart041 amount041 = true := by native_decide
theorem paid041 (bcl : Selection.Partitions.{u}) : Granted.{u} amount041 :=
  Cubic.obtain_all bcl Price.Atlas.complete tensors041 payment041
#print axioms tensors041
#print axioms payment041
#print axioms paid041
end L128.Bound23.Cubic.Data
