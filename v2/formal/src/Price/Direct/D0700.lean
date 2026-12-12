import Price.Reader
import Price.Bank
import Bound23.Terms.D0700
import Bound23.UpperA
namespace L128.Bound23.Price.Direct
open Lanes BankData
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def plansD0700 : List Plan := plansData% "data/charge/D0700.bin"
theorem auditD0700 : pairs layout measurements .east UpperA.slab
    (D0700.entries.filter (useRule 1002)) plansD0700 = true := by native_decide
theorem paidD0700 : PaidAt.{u} UpperA.slab 1002 D0700.entries :=
  paidAt checked auditD0700
#print axioms paidD0700
end L128.Bound23.Price.Direct
