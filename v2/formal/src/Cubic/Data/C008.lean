import Cubic.Check

namespace L128.Bound23.Cubic.Data
open Operator
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def chart008 : List Cubic.Rule := cubicData% "data/cubic/D008.bin"
def amount008 : List Quote := operatorQuote% "data/cubic/Q008.bin"
theorem tensors008 : chart008.all Cubic.Rule.test = true := by native_decide
theorem payment008 : Cubic.confirms Price.Atlas.page chart008 amount008 = true := by native_decide
theorem paid008 (bcl : Selection.Partitions.{u}) : Granted.{u} amount008 :=
  Cubic.obtain_all bcl Price.Atlas.complete tensors008 payment008
#print axioms tensors008
#print axioms payment008
#print axioms paid008
end L128.Bound23.Cubic.Data
