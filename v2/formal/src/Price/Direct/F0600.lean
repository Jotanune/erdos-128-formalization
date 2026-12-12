import Price.Reader
import Price.Bank
import Bound23.Terms.F0600
import Bound23.Tail
namespace L128.Bound23.Price.Direct
open Lanes BankData
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def plansF0600 : List Plan := plansData% "data/charge/F0600.bin"
theorem auditF0600 : pairs layout measurements .line Tail.slab
    (F0600.entries.filter (useRule 1056)) plansF0600 = true := by native_decide
theorem paidF0600 : PaidAt.{u} Tail.slab 1056 F0600.entries :=
  paidAt checked auditF0600
#print axioms paidF0600
end L128.Bound23.Price.Direct
