import Price.Reader
import Price.Bank
import Bound23.Terms.E0800
import Bound23.UpperB
namespace L128.Bound23.Price.Direct
open Lanes BankData
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def plansE0800 : List Plan := plansData% "data/charge/E0800.bin"
theorem auditE0800 : pairs layout measurements .line UpperB.slab
    (E0800.entries.filter (useRule 1002)) plansE0800 = true := by native_decide
theorem paidE0800 : PaidAt.{u} UpperB.slab 1002 E0800.entries :=
  paidAt checked auditE0800
#print axioms paidE0800
end L128.Bound23.Price.Direct
