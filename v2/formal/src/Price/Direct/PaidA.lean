import Price.Reader
import Price.Location
import Bound23.LedgerA
import Price.Direct.A0400
import Price.Direct.A0500
import Price.Direct.A0600
import Price.Direct.A0700
import Price.Direct.A0800
import Price.Direct.A0900
import Price.Direct.A1000
import Price.Direct.A1100
import Price.Direct.A1200
import Price.Direct.A1300
import Price.Direct.A1400
import Price.Direct.A1500
import Price.Direct.A1600
import Price.Direct.A1700
import Price.Direct.A1800
import Price.Direct.A1900
import Price.Direct.A2000
import Price.Direct.A2100
namespace L128.Bound23.Price.Direct
open Lanes BankData
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
theorem paidA0000 : PaidAt.{u} Lower.slab 1672 A0000.entries := empty (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidA0100 : PaidAt.{u} Lower.slab 1672 A0100.entries := empty (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidA0200 : PaidAt.{u} Lower.slab 1672 A0200.entries := empty (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidA0300 : PaidAt.{u} Lower.slab 1672 A0300.entries := empty (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidA2200 : PaidAt.{u} Lower.slab 1672 A2200.entries := empty (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidA2300 : PaidAt.{u} Lower.slab 1672 A2300.entries := empty (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidA2400 : PaidAt.{u} Lower.slab 1672 A2400.entries := empty (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidA2500 : PaidAt.{u} Lower.slab 1672 A2500.entries := empty (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidA2600 : PaidAt.{u} Lower.slab 1672 A2600.entries := empty (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidA2700 : PaidAt.{u} Lower.slab 1672 A2700.entries := empty (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidA2800 : PaidAt.{u} Lower.slab 1672 A2800.entries := empty (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidA2900 : PaidAt.{u} Lower.slab 1672 A2900.entries := empty (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidA3000 : PaidAt.{u} Lower.slab 1672 A3000.entries := empty (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidA3100 : PaidAt.{u} Lower.slab 1672 A3100.entries := empty (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidA3200 : PaidAt.{u} Lower.slab 1672 A3200.entries := empty (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidA3300 : PaidAt.{u} Lower.slab 1672 A3300.entries := empty (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidA3400 : PaidAt.{u} Lower.slab 1672 A3400.entries := empty (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidA3500 : PaidAt.{u} Lower.slab 1672 A3500.entries := empty (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidA3600 : PaidAt.{u} Lower.slab 1672 A3600.entries := empty (List.length_eq_zero_iff.mp (by decide +kernel))
theorem portionA : PaidAt.{u} Lower.slab 1672 LedgerA.entries :=
  (PaidAt.append (PaidAt.append (PaidAt.append (PaidAt.append (PaidAt.append paidA0000 paidA0100) (PaidAt.append paidA0200 paidA0300)) (PaidAt.append (PaidAt.append paidA0400 paidA0500) (PaidAt.append paidA0600 (PaidAt.append paidA0700 paidA0800)))) (PaidAt.append (PaidAt.append (PaidAt.append paidA0900 paidA1000) (PaidAt.append paidA1100 paidA1200)) (PaidAt.append (PaidAt.append paidA1300 paidA1400) (PaidAt.append paidA1500 (PaidAt.append paidA1600 paidA1700))))) (PaidAt.append (PaidAt.append (PaidAt.append (PaidAt.append paidA1800 paidA1900) (PaidAt.append paidA2000 paidA2100)) (PaidAt.append (PaidAt.append paidA2200 paidA2300) (PaidAt.append paidA2400 (PaidAt.append paidA2500 paidA2600)))) (PaidAt.append (PaidAt.append (PaidAt.append paidA2700 paidA2800) (PaidAt.append paidA2900 (PaidAt.append paidA3000 paidA3100))) (PaidAt.append (PaidAt.append paidA3200 paidA3300) (PaidAt.append paidA3400 (PaidAt.append paidA3500 paidA3600))))))
#print axioms portionA
end L128.Bound23.Price.Direct
