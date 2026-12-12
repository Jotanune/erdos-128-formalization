import Price.Reader
import Price.Bank
import Bound23.Terms.F0700
import Bound23.Tail
namespace L128.Bound23.Price.Direct
open Lanes BankData
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def plansF0700 : List Plan := plansData% "data/charge/F0700.bin"
theorem auditF0700 : pairs layout measurements .line Tail.slab
    (F0700.entries.filter (useRule 1056)) plansF0700 = true := by native_decide
theorem paidF0700 : PaidAt.{u} Tail.slab 1056 F0700.entries :=
  paidAt checked auditF0700
#print axioms paidF0700
end L128.Bound23.Price.Direct
