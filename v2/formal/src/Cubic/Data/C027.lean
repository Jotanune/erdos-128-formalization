import Cubic.Check

namespace L128.Bound23.Cubic.Data
open Operator
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def chart027 : List Cubic.Rule := cubicData% "data/cubic/D027.bin"
def amount027 : List Quote := operatorQuote% "data/cubic/Q027.bin"
theorem tensors027 : chart027.all Cubic.Rule.test = true := by native_decide
theorem payment027 : Cubic.confirms Price.Atlas.page chart027 amount027 = true := by native_decide
theorem paid027 (bcl : Selection.Partitions.{u}) : Granted.{u} amount027 :=
  Cubic.obtain_all bcl Price.Atlas.complete tensors027 payment027
#print axioms tensors027
#print axioms payment027
#print axioms paid027
end L128.Bound23.Cubic.Data
