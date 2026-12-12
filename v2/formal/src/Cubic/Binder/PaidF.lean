import Cubic.Link
import Bound23.LedgerF
import Cubic.Binder.F1500
import Cubic.Binder.F1600
namespace L128.Bound23.Cubic.Data
open Price Lanes Operator
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
theorem paidF0000 : Cubic.Covers.{u} Tail.slab F0000.entries := Cubic.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidF0100 : Cubic.Covers.{u} Tail.slab F0100.entries := Cubic.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidF0200 : Cubic.Covers.{u} Tail.slab F0200.entries := Cubic.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidF0300 : Cubic.Covers.{u} Tail.slab F0300.entries := Cubic.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidF0400 : Cubic.Covers.{u} Tail.slab F0400.entries := Cubic.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidF0500 : Cubic.Covers.{u} Tail.slab F0500.entries := Cubic.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidF0600 : Cubic.Covers.{u} Tail.slab F0600.entries := Cubic.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidF0700 : Cubic.Covers.{u} Tail.slab F0700.entries := Cubic.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidF0800 : Cubic.Covers.{u} Tail.slab F0800.entries := Cubic.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidF0900 : Cubic.Covers.{u} Tail.slab F0900.entries := Cubic.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidF1000 : Cubic.Covers.{u} Tail.slab F1000.entries := Cubic.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidF1100 : Cubic.Covers.{u} Tail.slab F1100.entries := Cubic.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidF1200 : Cubic.Covers.{u} Tail.slab F1200.entries := Cubic.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidF1300 : Cubic.Covers.{u} Tail.slab F1300.entries := Cubic.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidF1400 : Cubic.Covers.{u} Tail.slab F1400.entries := Cubic.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem portionF (bcl : Selection.Partitions.{u}) : Cubic.Covers.{u} Tail.slab LedgerF.entries :=
  (Cubic.Covers.append (Cubic.Covers.append (Cubic.Covers.append (Cubic.Covers.append paidF0000 paidF0100) (Cubic.Covers.append paidF0200 paidF0300)) (Cubic.Covers.append (Cubic.Covers.append paidF0400 paidF0500) (Cubic.Covers.append paidF0600 paidF0700))) (Cubic.Covers.append (Cubic.Covers.append (Cubic.Covers.append paidF0800 paidF0900) (Cubic.Covers.append paidF1000 paidF1100)) (Cubic.Covers.append (Cubic.Covers.append paidF1200 paidF1300) (Cubic.Covers.append paidF1400 (Cubic.Covers.append (paidF1500 bcl) (paidF1600 bcl))))))
#print axioms portionF
end L128.Bound23.Cubic.Data
