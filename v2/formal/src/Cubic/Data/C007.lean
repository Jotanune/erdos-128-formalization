import Cubic.Check

namespace L128.Bound23.Cubic.Data
open Operator
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def chart007 : List Cubic.Rule := cubicData% "data/cubic/D007.bin"
def amount007 : List Quote := operatorQuote% "data/cubic/Q007.bin"
theorem tensors007 : chart007.all Cubic.Rule.test = true := by native_decide
theorem payment007 : Cubic.confirms Price.Atlas.page chart007 amount007 = true := by native_decide
theorem paid007 (bcl : Selection.Partitions.{u}) : Granted.{u} amount007 :=
  Cubic.obtain_all bcl Price.Atlas.complete tensors007 payment007
#print axioms tensors007
#print axioms payment007
#print axioms paid007
end L128.Bound23.Cubic.Data
