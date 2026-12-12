import Cubic.Check

namespace L128.Bound23.Cubic.Data
open Operator
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def chart033 : List Cubic.Rule := cubicData% "data/cubic/D033.bin"
def amount033 : List Quote := operatorQuote% "data/cubic/Q033.bin"
theorem tensors033 : chart033.all Cubic.Rule.test = true := by native_decide
theorem payment033 : Cubic.confirms Price.Atlas.page chart033 amount033 = true := by native_decide
theorem paid033 (bcl : Selection.Partitions.{u}) : Granted.{u} amount033 :=
  Cubic.obtain_all bcl Price.Atlas.complete tensors033 payment033
#print axioms tensors033
#print axioms payment033
#print axioms paid033
end L128.Bound23.Cubic.Data
