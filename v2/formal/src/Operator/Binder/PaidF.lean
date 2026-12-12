import Operator.Uses
import Bound23.LedgerF
import Operator.Binder.F1300
import Operator.Binder.F1400
import Operator.Binder.F1500
namespace L128.Bound23.Operator.Data
open Price Lanes
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
theorem paidF0000 : Covers.{u} Tail.slab F0000.entries := no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidF0100 : Covers.{u} Tail.slab F0100.entries := no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidF0200 : Covers.{u} Tail.slab F0200.entries := no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidF0300 : Covers.{u} Tail.slab F0300.entries := no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidF0400 : Covers.{u} Tail.slab F0400.entries := no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidF0500 : Covers.{u} Tail.slab F0500.entries := no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidF0600 : Covers.{u} Tail.slab F0600.entries := no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidF0700 : Covers.{u} Tail.slab F0700.entries := no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidF0800 : Covers.{u} Tail.slab F0800.entries := no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidF0900 : Covers.{u} Tail.slab F0900.entries := no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidF1000 : Covers.{u} Tail.slab F1000.entries := no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidF1100 : Covers.{u} Tail.slab F1100.entries := no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidF1200 : Covers.{u} Tail.slab F1200.entries := no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidF1600 : Covers.{u} Tail.slab F1600.entries := no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem portionF : Covers.{u} Tail.slab LedgerF.entries :=
  (Covers.append (Covers.append (Covers.append (Covers.append paidF0000 paidF0100) (Covers.append paidF0200 paidF0300)) (Covers.append (Covers.append paidF0400 paidF0500) (Covers.append paidF0600 paidF0700))) (Covers.append (Covers.append (Covers.append paidF0800 paidF0900) (Covers.append paidF1000 paidF1100)) (Covers.append (Covers.append paidF1200 paidF1300) (Covers.append paidF1400 (Covers.append paidF1500 paidF1600)))))
#print axioms portionF
end L128.Bound23.Operator.Data
