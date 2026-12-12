import Ramp.Location
import Bound23.LedgerD
import Ramp.Binder.D1400
import Ramp.Binder.D1500
import Ramp.Binder.D1600
import Ramp.Binder.D1700
namespace L128.Bound23.Ramp.Data
open Price Lanes Operator
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
theorem paidD0000 : Ramp.Covers.{u} UpperA.slab D0000.entries := Ramp.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidD0100 : Ramp.Covers.{u} UpperA.slab D0100.entries := Ramp.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidD0200 : Ramp.Covers.{u} UpperA.slab D0200.entries := Ramp.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidD0300 : Ramp.Covers.{u} UpperA.slab D0300.entries := Ramp.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidD0400 : Ramp.Covers.{u} UpperA.slab D0400.entries := Ramp.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidD0500 : Ramp.Covers.{u} UpperA.slab D0500.entries := Ramp.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidD0600 : Ramp.Covers.{u} UpperA.slab D0600.entries := Ramp.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidD0700 : Ramp.Covers.{u} UpperA.slab D0700.entries := Ramp.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidD0800 : Ramp.Covers.{u} UpperA.slab D0800.entries := Ramp.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidD0900 : Ramp.Covers.{u} UpperA.slab D0900.entries := Ramp.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidD1000 : Ramp.Covers.{u} UpperA.slab D1000.entries := Ramp.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidD1100 : Ramp.Covers.{u} UpperA.slab D1100.entries := Ramp.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidD1200 : Ramp.Covers.{u} UpperA.slab D1200.entries := Ramp.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidD1300 : Ramp.Covers.{u} UpperA.slab D1300.entries := Ramp.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidD1800 : Ramp.Covers.{u} UpperA.slab D1800.entries := Ramp.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidD1900 : Ramp.Covers.{u} UpperA.slab D1900.entries := Ramp.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidD2000 : Ramp.Covers.{u} UpperA.slab D2000.entries := Ramp.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem portionD (bcl : Selection.Partitions.{u}) : Ramp.Covers.{u} UpperA.slab LedgerD.entries :=
  (Ramp.Covers.append (Ramp.Covers.append (Ramp.Covers.append (Ramp.Covers.append paidD0000 paidD0100) (Ramp.Covers.append paidD0200 (Ramp.Covers.append paidD0300 paidD0400))) (Ramp.Covers.append (Ramp.Covers.append paidD0500 paidD0600) (Ramp.Covers.append paidD0700 (Ramp.Covers.append paidD0800 paidD0900)))) (Ramp.Covers.append (Ramp.Covers.append (Ramp.Covers.append paidD1000 paidD1100) (Ramp.Covers.append paidD1200 (Ramp.Covers.append paidD1300 (paidD1400 bcl)))) (Ramp.Covers.append (Ramp.Covers.append (paidD1500 bcl) (Ramp.Covers.append (paidD1600 bcl) (paidD1700 bcl))) (Ramp.Covers.append paidD1800 (Ramp.Covers.append paidD1900 paidD2000)))))
#print axioms portionD
end L128.Bound23.Ramp.Data
