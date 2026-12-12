import Price.Reader
import Price.Location
import Bound23.LedgerE
import Price.Direct.E0200
import Price.Direct.E0300
import Price.Direct.E0400
import Price.Direct.E0500
import Price.Direct.E0600
import Price.Direct.E0700
import Price.Direct.E0800
import Price.Direct.E0900
import Price.Direct.E1000
import Price.Direct.E1100
import Price.Direct.E1200
namespace L128.Bound23.Price.Direct
open Lanes BankData
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
theorem paidE0000 : PaidAt.{u} UpperB.slab 1002 E0000.entries := empty (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidE0100 : PaidAt.{u} UpperB.slab 1002 E0100.entries := empty (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidE1300 : PaidAt.{u} UpperB.slab 1002 E1300.entries := empty (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidE1400 : PaidAt.{u} UpperB.slab 1002 E1400.entries := empty (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidE1500 : PaidAt.{u} UpperB.slab 1002 E1500.entries := empty (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidE1600 : PaidAt.{u} UpperB.slab 1002 E1600.entries := empty (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidE1700 : PaidAt.{u} UpperB.slab 1002 E1700.entries := empty (List.length_eq_zero_iff.mp (by decide +kernel))
theorem portionE : PaidAt.{u} UpperB.slab 1002 LedgerE.entries :=
  (PaidAt.append (PaidAt.append (PaidAt.append (PaidAt.append paidE0000 paidE0100) (PaidAt.append paidE0200 paidE0300)) (PaidAt.append (PaidAt.append paidE0400 paidE0500) (PaidAt.append paidE0600 (PaidAt.append paidE0700 paidE0800)))) (PaidAt.append (PaidAt.append (PaidAt.append paidE0900 paidE1000) (PaidAt.append paidE1100 paidE1200)) (PaidAt.append (PaidAt.append paidE1300 paidE1400) (PaidAt.append paidE1500 (PaidAt.append paidE1600 paidE1700)))))
#print axioms portionE
end L128.Bound23.Price.Direct
