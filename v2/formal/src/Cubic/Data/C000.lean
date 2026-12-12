import Cubic.Check

namespace L128.Bound23.Cubic.Data
open Operator
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def chart000 : List Cubic.Rule := cubicData% "data/cubic/D000.bin"
def amount000 : List Quote := operatorQuote% "data/cubic/Q000.bin"
theorem tensors000 : chart000.all Cubic.Rule.test = true := by native_decide
theorem payment000 : Cubic.confirms Price.Atlas.page chart000 amount000 = true := by native_decide
theorem paid000 (bcl : Selection.Partitions.{u}) : Granted.{u} amount000 :=
  Cubic.obtain_all bcl Price.Atlas.complete tensors000 payment000
#print axioms tensors000
#print axioms payment000
#print axioms paid000
end L128.Bound23.Cubic.Data
