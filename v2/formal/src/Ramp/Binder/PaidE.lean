import Ramp.Location
import Bound23.LedgerE
import Ramp.Binder.E1400
import Ramp.Binder.E1500
import Ramp.Binder.E1600
import Ramp.Binder.E1700
namespace L128.Bound23.Ramp.Data
open Price Lanes Operator
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
theorem paidE0000 : Ramp.Covers.{u} UpperB.slab E0000.entries := Ramp.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidE0100 : Ramp.Covers.{u} UpperB.slab E0100.entries := Ramp.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidE0200 : Ramp.Covers.{u} UpperB.slab E0200.entries := Ramp.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidE0300 : Ramp.Covers.{u} UpperB.slab E0300.entries := Ramp.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidE0400 : Ramp.Covers.{u} UpperB.slab E0400.entries := Ramp.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidE0500 : Ramp.Covers.{u} UpperB.slab E0500.entries := Ramp.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidE0600 : Ramp.Covers.{u} UpperB.slab E0600.entries := Ramp.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidE0700 : Ramp.Covers.{u} UpperB.slab E0700.entries := Ramp.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidE0800 : Ramp.Covers.{u} UpperB.slab E0800.entries := Ramp.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidE0900 : Ramp.Covers.{u} UpperB.slab E0900.entries := Ramp.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidE1000 : Ramp.Covers.{u} UpperB.slab E1000.entries := Ramp.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidE1100 : Ramp.Covers.{u} UpperB.slab E1100.entries := Ramp.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidE1200 : Ramp.Covers.{u} UpperB.slab E1200.entries := Ramp.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidE1300 : Ramp.Covers.{u} UpperB.slab E1300.entries := Ramp.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem portionE (bcl : Selection.Partitions.{u}) : Ramp.Covers.{u} UpperB.slab LedgerE.entries :=
  (Ramp.Covers.append (Ramp.Covers.append (Ramp.Covers.append (Ramp.Covers.append paidE0000 paidE0100) (Ramp.Covers.append paidE0200 paidE0300)) (Ramp.Covers.append (Ramp.Covers.append paidE0400 paidE0500) (Ramp.Covers.append paidE0600 (Ramp.Covers.append paidE0700 paidE0800)))) (Ramp.Covers.append (Ramp.Covers.append (Ramp.Covers.append paidE0900 paidE1000) (Ramp.Covers.append paidE1100 paidE1200)) (Ramp.Covers.append (Ramp.Covers.append paidE1300 (paidE1400 bcl)) (Ramp.Covers.append (paidE1500 bcl) (Ramp.Covers.append (paidE1600 bcl) (paidE1700 bcl))))))
#print axioms portionE
end L128.Bound23.Ramp.Data
