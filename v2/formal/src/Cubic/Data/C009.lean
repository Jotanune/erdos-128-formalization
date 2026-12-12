import Cubic.Check

namespace L128.Bound23.Cubic.Data
open Operator
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def chart009 : List Cubic.Rule := cubicData% "data/cubic/D009.bin"
def amount009 : List Quote := operatorQuote% "data/cubic/Q009.bin"
theorem tensors009 : chart009.all Cubic.Rule.test = true := by native_decide
theorem payment009 : Cubic.confirms Price.Atlas.page chart009 amount009 = true := by native_decide
theorem paid009 (bcl : Selection.Partitions.{u}) : Granted.{u} amount009 :=
  Cubic.obtain_all bcl Price.Atlas.complete tensors009 payment009
#print axioms tensors009
#print axioms payment009
#print axioms paid009
end L128.Bound23.Cubic.Data
