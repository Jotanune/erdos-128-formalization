import Price.Reader
import Price.Location
import Bound23.LedgerD
import Price.Direct.D0200
import Price.Direct.D0300
import Price.Direct.D0400
import Price.Direct.D0500
import Price.Direct.D0600
import Price.Direct.D0700
import Price.Direct.D0800
import Price.Direct.D0900
import Price.Direct.D1000
import Price.Direct.D1100
import Price.Direct.D1200
namespace L128.Bound23.Price.Direct
open Lanes BankData
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
theorem paidD0000 : PaidAt.{u} UpperA.slab 1002 D0000.entries := empty (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidD0100 : PaidAt.{u} UpperA.slab 1002 D0100.entries := empty (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidD1300 : PaidAt.{u} UpperA.slab 1002 D1300.entries := empty (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidD1400 : PaidAt.{u} UpperA.slab 1002 D1400.entries := empty (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidD1500 : PaidAt.{u} UpperA.slab 1002 D1500.entries := empty (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidD1600 : PaidAt.{u} UpperA.slab 1002 D1600.entries := empty (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidD1700 : PaidAt.{u} UpperA.slab 1002 D1700.entries := empty (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidD1800 : PaidAt.{u} UpperA.slab 1002 D1800.entries := empty (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidD1900 : PaidAt.{u} UpperA.slab 1002 D1900.entries := empty (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidD2000 : PaidAt.{u} UpperA.slab 1002 D2000.entries := empty (List.length_eq_zero_iff.mp (by decide +kernel))
theorem portionD : PaidAt.{u} UpperA.slab 1002 LedgerD.entries :=
  (PaidAt.append (PaidAt.append (PaidAt.append (PaidAt.append paidD0000 paidD0100) (PaidAt.append paidD0200 (PaidAt.append paidD0300 paidD0400))) (PaidAt.append (PaidAt.append paidD0500 paidD0600) (PaidAt.append paidD0700 (PaidAt.append paidD0800 paidD0900)))) (PaidAt.append (PaidAt.append (PaidAt.append paidD1000 paidD1100) (PaidAt.append paidD1200 (PaidAt.append paidD1300 paidD1400))) (PaidAt.append (PaidAt.append paidD1500 (PaidAt.append paidD1600 paidD1700)) (PaidAt.append paidD1800 (PaidAt.append paidD1900 paidD2000)))))
#print axioms portionD
end L128.Bound23.Price.Direct
