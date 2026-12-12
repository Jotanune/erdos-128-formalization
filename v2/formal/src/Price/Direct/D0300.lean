import Price.Reader
import Price.Bank
import Bound23.Terms.D0300
import Bound23.UpperA
namespace L128.Bound23.Price.Direct
open Lanes BankData
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def plansD0300 : List Plan := plansData% "data/charge/D0300.bin"
theorem auditD0300 : pairs layout measurements .east UpperA.slab
    (D0300.entries.filter (useRule 1002)) plansD0300 = true := by native_decide
theorem paidD0300 : PaidAt.{u} UpperA.slab 1002 D0300.entries :=
  paidAt checked auditD0300
#print axioms paidD0300
end L128.Bound23.Price.Direct
