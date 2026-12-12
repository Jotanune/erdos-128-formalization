import Price.Reader
import Price.Location
import Bound23.LedgerF
import Price.Direct.F0200
import Price.Direct.F0300
import Price.Direct.F0400
import Price.Direct.F0500
import Price.Direct.F0600
import Price.Direct.F0700
import Price.Direct.F0800
import Price.Direct.F0900
import Price.Direct.F1000
import Price.Direct.F1100
import Price.Direct.F1200
import Price.Direct.F1300
namespace L128.Bound23.Price.Direct
open Lanes BankData
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
theorem paidF0000 : PaidAt.{u} Tail.slab 1056 F0000.entries := empty (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidF0100 : PaidAt.{u} Tail.slab 1056 F0100.entries := empty (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidF1400 : PaidAt.{u} Tail.slab 1056 F1400.entries := empty (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidF1500 : PaidAt.{u} Tail.slab 1056 F1500.entries := empty (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidF1600 : PaidAt.{u} Tail.slab 1056 F1600.entries := empty (List.length_eq_zero_iff.mp (by decide +kernel))
theorem portionF : PaidAt.{u} Tail.slab 1056 LedgerF.entries :=
  (PaidAt.append (PaidAt.append (PaidAt.append (PaidAt.append paidF0000 paidF0100) (PaidAt.append paidF0200 paidF0300)) (PaidAt.append (PaidAt.append paidF0400 paidF0500) (PaidAt.append paidF0600 paidF0700))) (PaidAt.append (PaidAt.append (PaidAt.append paidF0800 paidF0900) (PaidAt.append paidF1000 paidF1100)) (PaidAt.append (PaidAt.append paidF1200 paidF1300) (PaidAt.append paidF1400 (PaidAt.append paidF1500 paidF1600)))))
#print axioms portionF
end L128.Bound23.Price.Direct
