import Price.Reader
import Price.Bank
import Bound23.Terms.D0600
import Bound23.UpperA
namespace L128.Bound23.Price.Direct
open Lanes BankData
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def plansD0600 : List Plan := plansData% "data/charge/D0600.bin"
theorem auditD0600 : pairs layout measurements .east UpperA.slab
    (D0600.entries.filter (useRule 1002)) plansD0600 = true := by native_decide
theorem paidD0600 : PaidAt.{u} UpperA.slab 1002 D0600.entries :=
  paidAt checked auditD0600
#print axioms paidD0600
end L128.Bound23.Price.Direct
