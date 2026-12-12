import Cubic.Check

namespace L128.Bound23.Cubic.Data
open Operator
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def chart037 : List Cubic.Rule := cubicData% "data/cubic/D037.bin"
def amount037 : List Quote := operatorQuote% "data/cubic/Q037.bin"
theorem tensors037 : chart037.all Cubic.Rule.test = true := by native_decide
theorem payment037 : Cubic.confirms Price.Atlas.page chart037 amount037 = true := by native_decide
theorem paid037 (bcl : Selection.Partitions.{u}) : Granted.{u} amount037 :=
  Cubic.obtain_all bcl Price.Atlas.complete tensors037 payment037
#print axioms tensors037
#print axioms payment037
#print axioms paid037
end L128.Bound23.Cubic.Data
