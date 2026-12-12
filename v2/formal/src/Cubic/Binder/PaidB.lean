import Cubic.Link
import Bound23.LedgerB
namespace L128.Bound23.Cubic.Data
open Price Lanes Operator
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
theorem paidB0000 : Cubic.Covers.{u} West.slab B0000.entries := Cubic.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidB0100 : Cubic.Covers.{u} West.slab B0100.entries := Cubic.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidB0200 : Cubic.Covers.{u} West.slab B0200.entries := Cubic.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidB0300 : Cubic.Covers.{u} West.slab B0300.entries := Cubic.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidB0400 : Cubic.Covers.{u} West.slab B0400.entries := Cubic.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidB0500 : Cubic.Covers.{u} West.slab B0500.entries := Cubic.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidB0600 : Cubic.Covers.{u} West.slab B0600.entries := Cubic.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidB0700 : Cubic.Covers.{u} West.slab B0700.entries := Cubic.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidB0800 : Cubic.Covers.{u} West.slab B0800.entries := Cubic.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidB0900 : Cubic.Covers.{u} West.slab B0900.entries := Cubic.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidB1000 : Cubic.Covers.{u} West.slab B1000.entries := Cubic.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidB1100 : Cubic.Covers.{u} West.slab B1100.entries := Cubic.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidB1200 : Cubic.Covers.{u} West.slab B1200.entries := Cubic.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidB1300 : Cubic.Covers.{u} West.slab B1300.entries := Cubic.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidB1400 : Cubic.Covers.{u} West.slab B1400.entries := Cubic.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidB1500 : Cubic.Covers.{u} West.slab B1500.entries := Cubic.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidB1600 : Cubic.Covers.{u} West.slab B1600.entries := Cubic.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidB1700 : Cubic.Covers.{u} West.slab B1700.entries := Cubic.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidB1800 : Cubic.Covers.{u} West.slab B1800.entries := Cubic.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidB1900 : Cubic.Covers.{u} West.slab B1900.entries := Cubic.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidB2000 : Cubic.Covers.{u} West.slab B2000.entries := Cubic.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidB2100 : Cubic.Covers.{u} West.slab B2100.entries := Cubic.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidB2200 : Cubic.Covers.{u} West.slab B2200.entries := Cubic.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidB2300 : Cubic.Covers.{u} West.slab B2300.entries := Cubic.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidB2400 : Cubic.Covers.{u} West.slab B2400.entries := Cubic.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidB2500 : Cubic.Covers.{u} West.slab B2500.entries := Cubic.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidB2600 : Cubic.Covers.{u} West.slab B2600.entries := Cubic.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidB2700 : Cubic.Covers.{u} West.slab B2700.entries := Cubic.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidB2800 : Cubic.Covers.{u} West.slab B2800.entries := Cubic.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidB2900 : Cubic.Covers.{u} West.slab B2900.entries := Cubic.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidB3000 : Cubic.Covers.{u} West.slab B3000.entries := Cubic.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidB3100 : Cubic.Covers.{u} West.slab B3100.entries := Cubic.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidB3200 : Cubic.Covers.{u} West.slab B3200.entries := Cubic.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidB3300 : Cubic.Covers.{u} West.slab B3300.entries := Cubic.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidB3400 : Cubic.Covers.{u} West.slab B3400.entries := Cubic.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidB3500 : Cubic.Covers.{u} West.slab B3500.entries := Cubic.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem portionB : Cubic.Covers.{u} West.slab LedgerB.entries :=
  (Cubic.Covers.append (Cubic.Covers.append (Cubic.Covers.append (Cubic.Covers.append (Cubic.Covers.append paidB0000 paidB0100) (Cubic.Covers.append paidB0200 paidB0300)) (Cubic.Covers.append (Cubic.Covers.append paidB0400 paidB0500) (Cubic.Covers.append paidB0600 (Cubic.Covers.append paidB0700 paidB0800)))) (Cubic.Covers.append (Cubic.Covers.append (Cubic.Covers.append paidB0900 paidB1000) (Cubic.Covers.append paidB1100 paidB1200)) (Cubic.Covers.append (Cubic.Covers.append paidB1300 paidB1400) (Cubic.Covers.append paidB1500 (Cubic.Covers.append paidB1600 paidB1700))))) (Cubic.Covers.append (Cubic.Covers.append (Cubic.Covers.append (Cubic.Covers.append paidB1800 paidB1900) (Cubic.Covers.append paidB2000 paidB2100)) (Cubic.Covers.append (Cubic.Covers.append paidB2200 paidB2300) (Cubic.Covers.append paidB2400 (Cubic.Covers.append paidB2500 paidB2600)))) (Cubic.Covers.append (Cubic.Covers.append (Cubic.Covers.append paidB2700 paidB2800) (Cubic.Covers.append paidB2900 paidB3000)) (Cubic.Covers.append (Cubic.Covers.append paidB3100 paidB3200) (Cubic.Covers.append paidB3300 (Cubic.Covers.append paidB3400 paidB3500))))))
#print axioms portionB
end L128.Bound23.Cubic.Data
