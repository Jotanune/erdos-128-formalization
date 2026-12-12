import Cubic.Check

namespace L128.Bound23.Cubic.Data
open Operator
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def chart034 : List Cubic.Rule := cubicData% "data/cubic/D034.bin"
def amount034 : List Quote := operatorQuote% "data/cubic/Q034.bin"
theorem tensors034 : chart034.all Cubic.Rule.test = true := by native_decide
theorem payment034 : Cubic.confirms Price.Atlas.page chart034 amount034 = true := by native_decide
theorem paid034 (bcl : Selection.Partitions.{u}) : Granted.{u} amount034 :=
  Cubic.obtain_all bcl Price.Atlas.complete tensors034 payment034
#print axioms tensors034
#print axioms payment034
#print axioms paid034
end L128.Bound23.Cubic.Data
