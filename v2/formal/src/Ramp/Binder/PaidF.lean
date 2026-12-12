import Ramp.Location
import Bound23.LedgerF
namespace L128.Bound23.Ramp.Data
open Price Lanes Operator
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
theorem paidF0000 : Ramp.Covers.{u} Tail.slab F0000.entries := Ramp.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidF0100 : Ramp.Covers.{u} Tail.slab F0100.entries := Ramp.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidF0200 : Ramp.Covers.{u} Tail.slab F0200.entries := Ramp.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidF0300 : Ramp.Covers.{u} Tail.slab F0300.entries := Ramp.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidF0400 : Ramp.Covers.{u} Tail.slab F0400.entries := Ramp.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidF0500 : Ramp.Covers.{u} Tail.slab F0500.entries := Ramp.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidF0600 : Ramp.Covers.{u} Tail.slab F0600.entries := Ramp.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidF0700 : Ramp.Covers.{u} Tail.slab F0700.entries := Ramp.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidF0800 : Ramp.Covers.{u} Tail.slab F0800.entries := Ramp.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidF0900 : Ramp.Covers.{u} Tail.slab F0900.entries := Ramp.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidF1000 : Ramp.Covers.{u} Tail.slab F1000.entries := Ramp.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidF1100 : Ramp.Covers.{u} Tail.slab F1100.entries := Ramp.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidF1200 : Ramp.Covers.{u} Tail.slab F1200.entries := Ramp.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidF1300 : Ramp.Covers.{u} Tail.slab F1300.entries := Ramp.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidF1400 : Ramp.Covers.{u} Tail.slab F1400.entries := Ramp.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidF1500 : Ramp.Covers.{u} Tail.slab F1500.entries := Ramp.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidF1600 : Ramp.Covers.{u} Tail.slab F1600.entries := Ramp.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem portionF : Ramp.Covers.{u} Tail.slab LedgerF.entries :=
  (Ramp.Covers.append (Ramp.Covers.append (Ramp.Covers.append (Ramp.Covers.append paidF0000 paidF0100) (Ramp.Covers.append paidF0200 paidF0300)) (Ramp.Covers.append (Ramp.Covers.append paidF0400 paidF0500) (Ramp.Covers.append paidF0600 paidF0700))) (Ramp.Covers.append (Ramp.Covers.append (Ramp.Covers.append paidF0800 paidF0900) (Ramp.Covers.append paidF1000 paidF1100)) (Ramp.Covers.append (Ramp.Covers.append paidF1200 paidF1300) (Ramp.Covers.append paidF1400 (Ramp.Covers.append paidF1500 paidF1600)))))
#print axioms portionF
end L128.Bound23.Ramp.Data
