import Price.Reader
import Price.Bank
import Bound23.Terms.E0200
import Bound23.UpperB
namespace L128.Bound23.Price.Direct
open Lanes BankData
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def plansE0200 : List Plan := plansData% "data/charge/E0200.bin"
theorem auditE0200 : pairs layout measurements .line UpperB.slab
    (E0200.entries.filter (useRule 1002)) plansE0200 = true := by native_decide
theorem paidE0200 : PaidAt.{u} UpperB.slab 1002 E0200.entries :=
  paidAt checked auditE0200
#print axioms paidE0200
end L128.Bound23.Price.Direct
