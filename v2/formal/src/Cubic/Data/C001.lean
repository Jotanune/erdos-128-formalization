import Cubic.Check

namespace L128.Bound23.Cubic.Data
open Operator
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def chart001 : List Cubic.Rule := cubicData% "data/cubic/D001.bin"
def amount001 : List Quote := operatorQuote% "data/cubic/Q001.bin"
theorem tensors001 : chart001.all Cubic.Rule.test = true := by native_decide
theorem payment001 : Cubic.confirms Price.Atlas.page chart001 amount001 = true := by native_decide
theorem paid001 (bcl : Selection.Partitions.{u}) : Granted.{u} amount001 :=
  Cubic.obtain_all bcl Price.Atlas.complete tensors001 payment001
#print axioms tensors001
#print axioms payment001
#print axioms paid001
end L128.Bound23.Cubic.Data
