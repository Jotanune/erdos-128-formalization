import Cubic.Check

namespace L128.Bound23.Cubic.Data
open Operator
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def chart032 : List Cubic.Rule := cubicData% "data/cubic/D032.bin"
def amount032 : List Quote := operatorQuote% "data/cubic/Q032.bin"
theorem tensors032 : chart032.all Cubic.Rule.test = true := by native_decide
theorem payment032 : Cubic.confirms Price.Atlas.page chart032 amount032 = true := by native_decide
theorem paid032 (bcl : Selection.Partitions.{u}) : Granted.{u} amount032 :=
  Cubic.obtain_all bcl Price.Atlas.complete tensors032 payment032
#print axioms tensors032
#print axioms payment032
#print axioms paid032
end L128.Bound23.Cubic.Data
