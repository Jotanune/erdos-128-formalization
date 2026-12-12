import Price.Reader
import Price.Bank
import Bound23.Terms.E0600
import Bound23.UpperB
namespace L128.Bound23.Price.Direct
open Lanes BankData
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def plansE0600 : List Plan := plansData% "data/charge/E0600.bin"
theorem auditE0600 : pairs layout measurements .line UpperB.slab
    (E0600.entries.filter (useRule 1002)) plansE0600 = true := by native_decide
theorem paidE0600 : PaidAt.{u} UpperB.slab 1002 E0600.entries :=
  paidAt checked auditE0600
#print axioms paidE0600
end L128.Bound23.Price.Direct
