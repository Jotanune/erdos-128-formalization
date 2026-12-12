import Price.Reader
import Price.Bank
import Bound23.Terms.F0500
import Bound23.Tail
namespace L128.Bound23.Price.Direct
open Lanes BankData
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def plansF0500 : List Plan := plansData% "data/charge/F0500.bin"
theorem auditF0500 : pairs layout measurements .line Tail.slab
    (F0500.entries.filter (useRule 1056)) plansF0500 = true := by native_decide
theorem paidF0500 : PaidAt.{u} Tail.slab 1056 F0500.entries :=
  paidAt checked auditF0500
#print axioms paidF0500
end L128.Bound23.Price.Direct
