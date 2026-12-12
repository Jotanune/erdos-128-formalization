import Cubic.Check

namespace L128.Bound23.Cubic.Data
open Operator
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def chart025 : List Cubic.Rule := cubicData% "data/cubic/D025.bin"
def amount025 : List Quote := operatorQuote% "data/cubic/Q025.bin"
theorem tensors025 : chart025.all Cubic.Rule.test = true := by native_decide
theorem payment025 : Cubic.confirms Price.Atlas.page chart025 amount025 = true := by native_decide
theorem paid025 (bcl : Selection.Partitions.{u}) : Granted.{u} amount025 :=
  Cubic.obtain_all bcl Price.Atlas.complete tensors025 payment025
#print axioms tensors025
#print axioms payment025
#print axioms paid025
end L128.Bound23.Cubic.Data
