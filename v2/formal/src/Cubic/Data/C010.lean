import Cubic.Check

namespace L128.Bound23.Cubic.Data
open Operator
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def chart010 : List Cubic.Rule := cubicData% "data/cubic/D010.bin"
def amount010 : List Quote := operatorQuote% "data/cubic/Q010.bin"
theorem tensors010 : chart010.all Cubic.Rule.test = true := by native_decide
theorem payment010 : Cubic.confirms Price.Atlas.page chart010 amount010 = true := by native_decide
theorem paid010 (bcl : Selection.Partitions.{u}) : Granted.{u} amount010 :=
  Cubic.obtain_all bcl Price.Atlas.complete tensors010 payment010
#print axioms tensors010
#print axioms payment010
#print axioms paid010
end L128.Bound23.Cubic.Data
