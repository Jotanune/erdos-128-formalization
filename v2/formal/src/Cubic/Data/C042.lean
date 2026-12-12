import Cubic.Check

namespace L128.Bound23.Cubic.Data
open Operator
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def chart042 : List Cubic.Rule := cubicData% "data/cubic/D042.bin"
def amount042 : List Quote := operatorQuote% "data/cubic/Q042.bin"
theorem tensors042 : chart042.all Cubic.Rule.test = true := by native_decide
theorem payment042 : Cubic.confirms Price.Atlas.page chart042 amount042 = true := by native_decide
theorem paid042 (bcl : Selection.Partitions.{u}) : Granted.{u} amount042 :=
  Cubic.obtain_all bcl Price.Atlas.complete tensors042 payment042
#print axioms tensors042
#print axioms payment042
#print axioms paid042
end L128.Bound23.Cubic.Data
