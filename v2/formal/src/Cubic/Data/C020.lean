import Cubic.Check

namespace L128.Bound23.Cubic.Data
open Operator
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def chart020 : List Cubic.Rule := cubicData% "data/cubic/D020.bin"
def amount020 : List Quote := operatorQuote% "data/cubic/Q020.bin"
theorem tensors020 : chart020.all Cubic.Rule.test = true := by native_decide
theorem payment020 : Cubic.confirms Price.Atlas.page chart020 amount020 = true := by native_decide
theorem paid020 (bcl : Selection.Partitions.{u}) : Granted.{u} amount020 :=
  Cubic.obtain_all bcl Price.Atlas.complete tensors020 payment020
#print axioms tensors020
#print axioms payment020
#print axioms paid020
end L128.Bound23.Cubic.Data
