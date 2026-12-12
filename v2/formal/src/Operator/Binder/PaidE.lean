import Operator.Uses
import Bound23.LedgerE
import Operator.Binder.E1200
import Operator.Binder.E1300
import Operator.Binder.E1400
namespace L128.Bound23.Operator.Data
open Price Lanes
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
theorem paidE0000 : Covers.{u} UpperB.slab E0000.entries := no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidE0100 : Covers.{u} UpperB.slab E0100.entries := no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidE0200 : Covers.{u} UpperB.slab E0200.entries := no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidE0300 : Covers.{u} UpperB.slab E0300.entries := no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidE0400 : Covers.{u} UpperB.slab E0400.entries := no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidE0500 : Covers.{u} UpperB.slab E0500.entries := no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidE0600 : Covers.{u} UpperB.slab E0600.entries := no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidE0700 : Covers.{u} UpperB.slab E0700.entries := no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidE0800 : Covers.{u} UpperB.slab E0800.entries := no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidE0900 : Covers.{u} UpperB.slab E0900.entries := no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidE1000 : Covers.{u} UpperB.slab E1000.entries := no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidE1100 : Covers.{u} UpperB.slab E1100.entries := no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidE1500 : Covers.{u} UpperB.slab E1500.entries := no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidE1600 : Covers.{u} UpperB.slab E1600.entries := no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidE1700 : Covers.{u} UpperB.slab E1700.entries := no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem portionE : Covers.{u} UpperB.slab LedgerE.entries :=
  (Covers.append (Covers.append (Covers.append (Covers.append paidE0000 paidE0100) (Covers.append paidE0200 paidE0300)) (Covers.append (Covers.append paidE0400 paidE0500) (Covers.append paidE0600 (Covers.append paidE0700 paidE0800)))) (Covers.append (Covers.append (Covers.append paidE0900 paidE1000) (Covers.append paidE1100 paidE1200)) (Covers.append (Covers.append paidE1300 paidE1400) (Covers.append paidE1500 (Covers.append paidE1600 paidE1700)))))
#print axioms portionE
end L128.Bound23.Operator.Data
