import Cubic.Check

namespace L128.Bound23.Cubic.Data
open Operator
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def chart013 : List Cubic.Rule := cubicData% "data/cubic/D013.bin"
def amount013 : List Quote := operatorQuote% "data/cubic/Q013.bin"
theorem tensors013 : chart013.all Cubic.Rule.test = true := by native_decide
theorem payment013 : Cubic.confirms Price.Atlas.page chart013 amount013 = true := by native_decide
theorem paid013 (bcl : Selection.Partitions.{u}) : Granted.{u} amount013 :=
  Cubic.obtain_all bcl Price.Atlas.complete tensors013 payment013
#print axioms tensors013
#print axioms payment013
#print axioms paid013
end L128.Bound23.Cubic.Data
