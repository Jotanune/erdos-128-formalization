import Cubic.Link
import Bound23.LedgerD
import Cubic.Binder.D1700
import Cubic.Binder.D1800
import Cubic.Binder.D1900
import Cubic.Binder.D2000
namespace L128.Bound23.Cubic.Data
open Price Lanes Operator
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
theorem paidD0000 : Cubic.Covers.{u} UpperA.slab D0000.entries := Cubic.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidD0100 : Cubic.Covers.{u} UpperA.slab D0100.entries := Cubic.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidD0200 : Cubic.Covers.{u} UpperA.slab D0200.entries := Cubic.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidD0300 : Cubic.Covers.{u} UpperA.slab D0300.entries := Cubic.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidD0400 : Cubic.Covers.{u} UpperA.slab D0400.entries := Cubic.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidD0500 : Cubic.Covers.{u} UpperA.slab D0500.entries := Cubic.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidD0600 : Cubic.Covers.{u} UpperA.slab D0600.entries := Cubic.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidD0700 : Cubic.Covers.{u} UpperA.slab D0700.entries := Cubic.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidD0800 : Cubic.Covers.{u} UpperA.slab D0800.entries := Cubic.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidD0900 : Cubic.Covers.{u} UpperA.slab D0900.entries := Cubic.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidD1000 : Cubic.Covers.{u} UpperA.slab D1000.entries := Cubic.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidD1100 : Cubic.Covers.{u} UpperA.slab D1100.entries := Cubic.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidD1200 : Cubic.Covers.{u} UpperA.slab D1200.entries := Cubic.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidD1300 : Cubic.Covers.{u} UpperA.slab D1300.entries := Cubic.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidD1400 : Cubic.Covers.{u} UpperA.slab D1400.entries := Cubic.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidD1500 : Cubic.Covers.{u} UpperA.slab D1500.entries := Cubic.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidD1600 : Cubic.Covers.{u} UpperA.slab D1600.entries := Cubic.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem portionD (bcl : Selection.Partitions.{u}) : Cubic.Covers.{u} UpperA.slab LedgerD.entries :=
  (Cubic.Covers.append (Cubic.Covers.append (Cubic.Covers.append (Cubic.Covers.append paidD0000 paidD0100) (Cubic.Covers.append paidD0200 (Cubic.Covers.append paidD0300 paidD0400))) (Cubic.Covers.append (Cubic.Covers.append paidD0500 paidD0600) (Cubic.Covers.append paidD0700 (Cubic.Covers.append paidD0800 paidD0900)))) (Cubic.Covers.append (Cubic.Covers.append (Cubic.Covers.append paidD1000 paidD1100) (Cubic.Covers.append paidD1200 (Cubic.Covers.append paidD1300 paidD1400))) (Cubic.Covers.append (Cubic.Covers.append paidD1500 (Cubic.Covers.append paidD1600 (paidD1700 bcl))) (Cubic.Covers.append (paidD1800 bcl) (Cubic.Covers.append (paidD1900 bcl) (paidD2000 bcl))))))
#print axioms portionD
end L128.Bound23.Cubic.Data
