import Cubic.Check

namespace L128.Bound23.Cubic.Data
open Operator
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def chart003 : List Cubic.Rule := cubicData% "data/cubic/D003.bin"
def amount003 : List Quote := operatorQuote% "data/cubic/Q003.bin"
theorem tensors003 : chart003.all Cubic.Rule.test = true := by native_decide
theorem payment003 : Cubic.confirms Price.Atlas.page chart003 amount003 = true := by native_decide
theorem paid003 (bcl : Selection.Partitions.{u}) : Granted.{u} amount003 :=
  Cubic.obtain_all bcl Price.Atlas.complete tensors003 payment003
#print axioms tensors003
#print axioms payment003
#print axioms paid003
end L128.Bound23.Cubic.Data
