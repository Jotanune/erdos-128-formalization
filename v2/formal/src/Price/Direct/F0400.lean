import Price.Reader
import Price.Bank
import Bound23.Terms.F0400
import Bound23.Tail
namespace L128.Bound23.Price.Direct
open Lanes BankData
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def plansF0400 : List Plan := plansData% "data/charge/F0400.bin"
theorem auditF0400 : pairs layout measurements .line Tail.slab
    (F0400.entries.filter (useRule 1056)) plansF0400 = true := by native_decide
theorem paidF0400 : PaidAt.{u} Tail.slab 1056 F0400.entries :=
  paidAt checked auditF0400
#print axioms paidF0400
end L128.Bound23.Price.Direct
