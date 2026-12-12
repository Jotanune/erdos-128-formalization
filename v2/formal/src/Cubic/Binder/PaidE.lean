import Cubic.Link
import Bound23.LedgerE
namespace L128.Bound23.Cubic.Data
open Price Lanes Operator
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
theorem paidE0000 : Cubic.Covers.{u} UpperB.slab E0000.entries := Cubic.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidE0100 : Cubic.Covers.{u} UpperB.slab E0100.entries := Cubic.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidE0200 : Cubic.Covers.{u} UpperB.slab E0200.entries := Cubic.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidE0300 : Cubic.Covers.{u} UpperB.slab E0300.entries := Cubic.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidE0400 : Cubic.Covers.{u} UpperB.slab E0400.entries := Cubic.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidE0500 : Cubic.Covers.{u} UpperB.slab E0500.entries := Cubic.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidE0600 : Cubic.Covers.{u} UpperB.slab E0600.entries := Cubic.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidE0700 : Cubic.Covers.{u} UpperB.slab E0700.entries := Cubic.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidE0800 : Cubic.Covers.{u} UpperB.slab E0800.entries := Cubic.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidE0900 : Cubic.Covers.{u} UpperB.slab E0900.entries := Cubic.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidE1000 : Cubic.Covers.{u} UpperB.slab E1000.entries := Cubic.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidE1100 : Cubic.Covers.{u} UpperB.slab E1100.entries := Cubic.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidE1200 : Cubic.Covers.{u} UpperB.slab E1200.entries := Cubic.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidE1300 : Cubic.Covers.{u} UpperB.slab E1300.entries := Cubic.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidE1400 : Cubic.Covers.{u} UpperB.slab E1400.entries := Cubic.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidE1500 : Cubic.Covers.{u} UpperB.slab E1500.entries := Cubic.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidE1600 : Cubic.Covers.{u} UpperB.slab E1600.entries := Cubic.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidE1700 : Cubic.Covers.{u} UpperB.slab E1700.entries := Cubic.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem portionE : Cubic.Covers.{u} UpperB.slab LedgerE.entries :=
  (Cubic.Covers.append (Cubic.Covers.append (Cubic.Covers.append (Cubic.Covers.append paidE0000 paidE0100) (Cubic.Covers.append paidE0200 paidE0300)) (Cubic.Covers.append (Cubic.Covers.append paidE0400 paidE0500) (Cubic.Covers.append paidE0600 (Cubic.Covers.append paidE0700 paidE0800)))) (Cubic.Covers.append (Cubic.Covers.append (Cubic.Covers.append paidE0900 paidE1000) (Cubic.Covers.append paidE1100 paidE1200)) (Cubic.Covers.append (Cubic.Covers.append paidE1300 paidE1400) (Cubic.Covers.append paidE1500 (Cubic.Covers.append paidE1600 paidE1700)))))
#print axioms portionE
end L128.Bound23.Cubic.Data
