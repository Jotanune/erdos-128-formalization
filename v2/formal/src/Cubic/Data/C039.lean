import Cubic.Check

namespace L128.Bound23.Cubic.Data
open Operator
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def chart039 : List Cubic.Rule := cubicData% "data/cubic/D039.bin"
def amount039 : List Quote := operatorQuote% "data/cubic/Q039.bin"
theorem tensors039 : chart039.all Cubic.Rule.test = true := by native_decide
theorem payment039 : Cubic.confirms Price.Atlas.page chart039 amount039 = true := by native_decide
theorem paid039 (bcl : Selection.Partitions.{u}) : Granted.{u} amount039 :=
  Cubic.obtain_all bcl Price.Atlas.complete tensors039 payment039
#print axioms tensors039
#print axioms payment039
#print axioms paid039
end L128.Bound23.Cubic.Data
