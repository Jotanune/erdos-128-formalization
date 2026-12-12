import Price.Reader
import Price.Location
import Bound23.LedgerB
import Price.Direct.B0400
import Price.Direct.B0500
import Price.Direct.B0600
import Price.Direct.B0700
import Price.Direct.B0800
import Price.Direct.B0900
import Price.Direct.B1000
import Price.Direct.B1100
import Price.Direct.B1200
import Price.Direct.B1300
import Price.Direct.B1400
import Price.Direct.B1500
import Price.Direct.B1600
import Price.Direct.B1700
import Price.Direct.B1800
import Price.Direct.B1900
import Price.Direct.B2000
import Price.Direct.B2100
namespace L128.Bound23.Price.Direct
open Lanes BankData
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
theorem paidB0000 : PaidAt.{u} West.slab 1672 B0000.entries := empty (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidB0100 : PaidAt.{u} West.slab 1672 B0100.entries := empty (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidB0200 : PaidAt.{u} West.slab 1672 B0200.entries := empty (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidB0300 : PaidAt.{u} West.slab 1672 B0300.entries := empty (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidB2200 : PaidAt.{u} West.slab 1672 B2200.entries := empty (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidB2300 : PaidAt.{u} West.slab 1672 B2300.entries := empty (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidB2400 : PaidAt.{u} West.slab 1672 B2400.entries := empty (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidB2500 : PaidAt.{u} West.slab 1672 B2500.entries := empty (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidB2600 : PaidAt.{u} West.slab 1672 B2600.entries := empty (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidB2700 : PaidAt.{u} West.slab 1672 B2700.entries := empty (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidB2800 : PaidAt.{u} West.slab 1672 B2800.entries := empty (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidB2900 : PaidAt.{u} West.slab 1672 B2900.entries := empty (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidB3000 : PaidAt.{u} West.slab 1672 B3000.entries := empty (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidB3100 : PaidAt.{u} West.slab 1672 B3100.entries := empty (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidB3200 : PaidAt.{u} West.slab 1672 B3200.entries := empty (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidB3300 : PaidAt.{u} West.slab 1672 B3300.entries := empty (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidB3400 : PaidAt.{u} West.slab 1672 B3400.entries := empty (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidB3500 : PaidAt.{u} West.slab 1672 B3500.entries := empty (List.length_eq_zero_iff.mp (by decide +kernel))
theorem portionB : PaidAt.{u} West.slab 1672 LedgerB.entries :=
  (PaidAt.append (PaidAt.append (PaidAt.append (PaidAt.append (PaidAt.append paidB0000 paidB0100) (PaidAt.append paidB0200 paidB0300)) (PaidAt.append (PaidAt.append paidB0400 paidB0500) (PaidAt.append paidB0600 (PaidAt.append paidB0700 paidB0800)))) (PaidAt.append (PaidAt.append (PaidAt.append paidB0900 paidB1000) (PaidAt.append paidB1100 paidB1200)) (PaidAt.append (PaidAt.append paidB1300 paidB1400) (PaidAt.append paidB1500 (PaidAt.append paidB1600 paidB1700))))) (PaidAt.append (PaidAt.append (PaidAt.append (PaidAt.append paidB1800 paidB1900) (PaidAt.append paidB2000 paidB2100)) (PaidAt.append (PaidAt.append paidB2200 paidB2300) (PaidAt.append paidB2400 (PaidAt.append paidB2500 paidB2600)))) (PaidAt.append (PaidAt.append (PaidAt.append paidB2700 paidB2800) (PaidAt.append paidB2900 paidB3000)) (PaidAt.append (PaidAt.append paidB3100 paidB3200) (PaidAt.append paidB3300 (PaidAt.append paidB3400 paidB3500))))))
#print axioms portionB
end L128.Bound23.Price.Direct
