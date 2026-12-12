import Operator.Uses
import Bound23.LedgerD
import Operator.Binder.D1200
import Operator.Binder.D1300
import Operator.Binder.D1400
namespace L128.Bound23.Operator.Data
open Price Lanes
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
theorem paidD0000 : Covers.{u} UpperA.slab D0000.entries := no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidD0100 : Covers.{u} UpperA.slab D0100.entries := no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidD0200 : Covers.{u} UpperA.slab D0200.entries := no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidD0300 : Covers.{u} UpperA.slab D0300.entries := no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidD0400 : Covers.{u} UpperA.slab D0400.entries := no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidD0500 : Covers.{u} UpperA.slab D0500.entries := no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidD0600 : Covers.{u} UpperA.slab D0600.entries := no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidD0700 : Covers.{u} UpperA.slab D0700.entries := no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidD0800 : Covers.{u} UpperA.slab D0800.entries := no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidD0900 : Covers.{u} UpperA.slab D0900.entries := no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidD1000 : Covers.{u} UpperA.slab D1000.entries := no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidD1100 : Covers.{u} UpperA.slab D1100.entries := no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidD1500 : Covers.{u} UpperA.slab D1500.entries := no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidD1600 : Covers.{u} UpperA.slab D1600.entries := no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidD1700 : Covers.{u} UpperA.slab D1700.entries := no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidD1800 : Covers.{u} UpperA.slab D1800.entries := no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidD1900 : Covers.{u} UpperA.slab D1900.entries := no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidD2000 : Covers.{u} UpperA.slab D2000.entries := no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem portionD : Covers.{u} UpperA.slab LedgerD.entries :=
  (Covers.append (Covers.append (Covers.append (Covers.append paidD0000 paidD0100) (Covers.append paidD0200 (Covers.append paidD0300 paidD0400))) (Covers.append (Covers.append paidD0500 paidD0600) (Covers.append paidD0700 (Covers.append paidD0800 paidD0900)))) (Covers.append (Covers.append (Covers.append paidD1000 paidD1100) (Covers.append paidD1200 (Covers.append paidD1300 paidD1400))) (Covers.append (Covers.append paidD1500 (Covers.append paidD1600 paidD1700)) (Covers.append paidD1800 (Covers.append paidD1900 paidD2000)))))
#print axioms portionD
end L128.Bound23.Operator.Data
