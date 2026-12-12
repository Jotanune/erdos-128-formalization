import Cubic.Check

namespace L128.Bound23.Cubic.Data
open Operator
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def chart006 : List Cubic.Rule := cubicData% "data/cubic/D006.bin"
def amount006 : List Quote := operatorQuote% "data/cubic/Q006.bin"
theorem tensors006 : chart006.all Cubic.Rule.test = true := by native_decide
theorem payment006 : Cubic.confirms Price.Atlas.page chart006 amount006 = true := by native_decide
theorem paid006 (bcl : Selection.Partitions.{u}) : Granted.{u} amount006 :=
  Cubic.obtain_all bcl Price.Atlas.complete tensors006 payment006
#print axioms tensors006
#print axioms payment006
#print axioms paid006
end L128.Bound23.Cubic.Data
