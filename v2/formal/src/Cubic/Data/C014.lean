import Cubic.Check

namespace L128.Bound23.Cubic.Data
open Operator
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def chart014 : List Cubic.Rule := cubicData% "data/cubic/D014.bin"
def amount014 : List Quote := operatorQuote% "data/cubic/Q014.bin"
theorem tensors014 : chart014.all Cubic.Rule.test = true := by native_decide
theorem payment014 : Cubic.confirms Price.Atlas.page chart014 amount014 = true := by native_decide
theorem paid014 (bcl : Selection.Partitions.{u}) : Granted.{u} amount014 :=
  Cubic.obtain_all bcl Price.Atlas.complete tensors014 payment014
#print axioms tensors014
#print axioms payment014
#print axioms paid014
end L128.Bound23.Cubic.Data
