import Cubic.Check

namespace L128.Bound23.Cubic.Data
open Operator
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def chart029 : List Cubic.Rule := cubicData% "data/cubic/D029.bin"
def amount029 : List Quote := operatorQuote% "data/cubic/Q029.bin"
theorem tensors029 : chart029.all Cubic.Rule.test = true := by native_decide
theorem payment029 : Cubic.confirms Price.Atlas.page chart029 amount029 = true := by native_decide
theorem paid029 (bcl : Selection.Partitions.{u}) : Granted.{u} amount029 :=
  Cubic.obtain_all bcl Price.Atlas.complete tensors029 payment029
#print axioms tensors029
#print axioms payment029
#print axioms paid029
end L128.Bound23.Cubic.Data
