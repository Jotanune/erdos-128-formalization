import Operator.Uses
import Bound23.LedgerA
import Operator.Binder.A2100
import Operator.Binder.A2200
import Operator.Binder.A2300
import Operator.Binder.A2400
import Operator.Binder.A2500
import Operator.Binder.A2600
import Operator.Binder.A2700
import Operator.Binder.A2800
import Operator.Binder.A2900
import Operator.Binder.A3000
import Operator.Binder.A3100
import Operator.Binder.A3200
namespace L128.Bound23.Operator.Data
open Price Lanes
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
theorem paidA0000 : Covers.{u} Lower.slab A0000.entries := no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidA0100 : Covers.{u} Lower.slab A0100.entries := no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidA0200 : Covers.{u} Lower.slab A0200.entries := no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidA0300 : Covers.{u} Lower.slab A0300.entries := no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidA0400 : Covers.{u} Lower.slab A0400.entries := no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidA0500 : Covers.{u} Lower.slab A0500.entries := no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidA0600 : Covers.{u} Lower.slab A0600.entries := no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidA0700 : Covers.{u} Lower.slab A0700.entries := no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidA0800 : Covers.{u} Lower.slab A0800.entries := no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidA0900 : Covers.{u} Lower.slab A0900.entries := no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidA1000 : Covers.{u} Lower.slab A1000.entries := no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidA1100 : Covers.{u} Lower.slab A1100.entries := no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidA1200 : Covers.{u} Lower.slab A1200.entries := no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidA1300 : Covers.{u} Lower.slab A1300.entries := no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidA1400 : Covers.{u} Lower.slab A1400.entries := no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidA1500 : Covers.{u} Lower.slab A1500.entries := no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidA1600 : Covers.{u} Lower.slab A1600.entries := no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidA1700 : Covers.{u} Lower.slab A1700.entries := no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidA1800 : Covers.{u} Lower.slab A1800.entries := no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidA1900 : Covers.{u} Lower.slab A1900.entries := no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidA2000 : Covers.{u} Lower.slab A2000.entries := no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidA3300 : Covers.{u} Lower.slab A3300.entries := no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidA3400 : Covers.{u} Lower.slab A3400.entries := no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidA3500 : Covers.{u} Lower.slab A3500.entries := no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidA3600 : Covers.{u} Lower.slab A3600.entries := no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem portionA : Covers.{u} Lower.slab LedgerA.entries :=
  (Covers.append (Covers.append (Covers.append (Covers.append (Covers.append paidA0000 paidA0100) (Covers.append paidA0200 paidA0300)) (Covers.append (Covers.append paidA0400 paidA0500) (Covers.append paidA0600 (Covers.append paidA0700 paidA0800)))) (Covers.append (Covers.append (Covers.append paidA0900 paidA1000) (Covers.append paidA1100 paidA1200)) (Covers.append (Covers.append paidA1300 paidA1400) (Covers.append paidA1500 (Covers.append paidA1600 paidA1700))))) (Covers.append (Covers.append (Covers.append (Covers.append paidA1800 paidA1900) (Covers.append paidA2000 paidA2100)) (Covers.append (Covers.append paidA2200 paidA2300) (Covers.append paidA2400 (Covers.append paidA2500 paidA2600)))) (Covers.append (Covers.append (Covers.append paidA2700 paidA2800) (Covers.append paidA2900 (Covers.append paidA3000 paidA3100))) (Covers.append (Covers.append paidA3200 paidA3300) (Covers.append paidA3400 (Covers.append paidA3500 paidA3600))))))
#print axioms portionA
end L128.Bound23.Operator.Data
