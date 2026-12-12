import Cubic.Check

namespace L128.Bound23.Cubic.Data
open Operator
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def chart011 : List Cubic.Rule := cubicData% "data/cubic/D011.bin"
def amount011 : List Quote := operatorQuote% "data/cubic/Q011.bin"
theorem tensors011 : chart011.all Cubic.Rule.test = true := by native_decide
theorem payment011 : Cubic.confirms Price.Atlas.page chart011 amount011 = true := by native_decide
theorem paid011 (bcl : Selection.Partitions.{u}) : Granted.{u} amount011 :=
  Cubic.obtain_all bcl Price.Atlas.complete tensors011 payment011
#print axioms tensors011
#print axioms payment011
#print axioms paid011
end L128.Bound23.Cubic.Data
