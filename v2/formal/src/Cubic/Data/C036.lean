import Cubic.Check

namespace L128.Bound23.Cubic.Data
open Operator
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def chart036 : List Cubic.Rule := cubicData% "data/cubic/D036.bin"
def amount036 : List Quote := operatorQuote% "data/cubic/Q036.bin"
theorem tensors036 : chart036.all Cubic.Rule.test = true := by native_decide
theorem payment036 : Cubic.confirms Price.Atlas.page chart036 amount036 = true := by native_decide
theorem paid036 (bcl : Selection.Partitions.{u}) : Granted.{u} amount036 :=
  Cubic.obtain_all bcl Price.Atlas.complete tensors036 payment036
#print axioms tensors036
#print axioms payment036
#print axioms paid036
end L128.Bound23.Cubic.Data
