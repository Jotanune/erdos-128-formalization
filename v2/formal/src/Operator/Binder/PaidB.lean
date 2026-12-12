import Operator.Uses
import Bound23.LedgerB
import Operator.Binder.B2100
import Operator.Binder.B2200
import Operator.Binder.B2300
import Operator.Binder.B2400
import Operator.Binder.B2500
import Operator.Binder.B2600
import Operator.Binder.B2700
import Operator.Binder.B2800
import Operator.Binder.B2900
import Operator.Binder.B3000
import Operator.Binder.B3100
import Operator.Binder.B3200
namespace L128.Bound23.Operator.Data
open Price Lanes
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
theorem paidB0000 : Covers.{u} West.slab B0000.entries := no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidB0100 : Covers.{u} West.slab B0100.entries := no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidB0200 : Covers.{u} West.slab B0200.entries := no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidB0300 : Covers.{u} West.slab B0300.entries := no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidB0400 : Covers.{u} West.slab B0400.entries := no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidB0500 : Covers.{u} West.slab B0500.entries := no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidB0600 : Covers.{u} West.slab B0600.entries := no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidB0700 : Covers.{u} West.slab B0700.entries := no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidB0800 : Covers.{u} West.slab B0800.entries := no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidB0900 : Covers.{u} West.slab B0900.entries := no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidB1000 : Covers.{u} West.slab B1000.entries := no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidB1100 : Covers.{u} West.slab B1100.entries := no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidB1200 : Covers.{u} West.slab B1200.entries := no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidB1300 : Covers.{u} West.slab B1300.entries := no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidB1400 : Covers.{u} West.slab B1400.entries := no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidB1500 : Covers.{u} West.slab B1500.entries := no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidB1600 : Covers.{u} West.slab B1600.entries := no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidB1700 : Covers.{u} West.slab B1700.entries := no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidB1800 : Covers.{u} West.slab B1800.entries := no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidB1900 : Covers.{u} West.slab B1900.entries := no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidB2000 : Covers.{u} West.slab B2000.entries := no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidB3300 : Covers.{u} West.slab B3300.entries := no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidB3400 : Covers.{u} West.slab B3400.entries := no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidB3500 : Covers.{u} West.slab B3500.entries := no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem portionB : Covers.{u} West.slab LedgerB.entries :=
  (Covers.append (Covers.append (Covers.append (Covers.append (Covers.append paidB0000 paidB0100) (Covers.append paidB0200 paidB0300)) (Covers.append (Covers.append paidB0400 paidB0500) (Covers.append paidB0600 (Covers.append paidB0700 paidB0800)))) (Covers.append (Covers.append (Covers.append paidB0900 paidB1000) (Covers.append paidB1100 paidB1200)) (Covers.append (Covers.append paidB1300 paidB1400) (Covers.append paidB1500 (Covers.append paidB1600 paidB1700))))) (Covers.append (Covers.append (Covers.append (Covers.append paidB1800 paidB1900) (Covers.append paidB2000 paidB2100)) (Covers.append (Covers.append paidB2200 paidB2300) (Covers.append paidB2400 (Covers.append paidB2500 paidB2600)))) (Covers.append (Covers.append (Covers.append paidB2700 paidB2800) (Covers.append paidB2900 paidB3000)) (Covers.append (Covers.append paidB3100 paidB3200) (Covers.append paidB3300 (Covers.append paidB3400 paidB3500))))))
#print axioms portionB
end L128.Bound23.Operator.Data
