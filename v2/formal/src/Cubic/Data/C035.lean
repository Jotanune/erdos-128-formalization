import Cubic.Check

namespace L128.Bound23.Cubic.Data
open Operator
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def chart035 : List Cubic.Rule := cubicData% "data/cubic/D035.bin"
def amount035 : List Quote := operatorQuote% "data/cubic/Q035.bin"
theorem tensors035 : chart035.all Cubic.Rule.test = true := by native_decide
theorem payment035 : Cubic.confirms Price.Atlas.page chart035 amount035 = true := by native_decide
theorem paid035 (bcl : Selection.Partitions.{u}) : Granted.{u} amount035 :=
  Cubic.obtain_all bcl Price.Atlas.complete tensors035 payment035
#print axioms tensors035
#print axioms payment035
#print axioms paid035
end L128.Bound23.Cubic.Data
