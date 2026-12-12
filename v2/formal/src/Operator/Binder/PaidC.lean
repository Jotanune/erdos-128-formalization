import Operator.Uses
import Bound23.LedgerC
namespace L128.Bound23.Operator.Data
open Price Lanes
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
theorem paidC0000 : Covers.{u} Central.slab C0000.entries := no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidC0100 : Covers.{u} Central.slab C0100.entries := no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidC0200 : Covers.{u} Central.slab C0200.entries := no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidC0300 : Covers.{u} Central.slab C0300.entries := no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem portionC : Covers.{u} Central.slab LedgerC.entries :=
  (Covers.append (Covers.append paidC0000 paidC0100) (Covers.append paidC0200 paidC0300))
#print axioms portionC
end L128.Bound23.Operator.Data
