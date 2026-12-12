import Cubic.Check

namespace L128.Bound23.Cubic.Data
open Operator
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def chart019 : List Cubic.Rule := cubicData% "data/cubic/D019.bin"
def amount019 : List Quote := operatorQuote% "data/cubic/Q019.bin"
theorem tensors019 : chart019.all Cubic.Rule.test = true := by native_decide
theorem payment019 : Cubic.confirms Price.Atlas.page chart019 amount019 = true := by native_decide
theorem paid019 (bcl : Selection.Partitions.{u}) : Granted.{u} amount019 :=
  Cubic.obtain_all bcl Price.Atlas.complete tensors019 payment019
#print axioms tensors019
#print axioms payment019
#print axioms paid019
end L128.Bound23.Cubic.Data
