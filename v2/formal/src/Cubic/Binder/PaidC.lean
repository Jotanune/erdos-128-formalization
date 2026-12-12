import Cubic.Link
import Bound23.LedgerC
namespace L128.Bound23.Cubic.Data
open Price Lanes Operator
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
theorem paidC0000 : Cubic.Covers.{u} Central.slab C0000.entries := Cubic.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidC0100 : Cubic.Covers.{u} Central.slab C0100.entries := Cubic.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidC0200 : Cubic.Covers.{u} Central.slab C0200.entries := Cubic.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidC0300 : Cubic.Covers.{u} Central.slab C0300.entries := Cubic.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem portionC : Cubic.Covers.{u} Central.slab LedgerC.entries :=
  (Cubic.Covers.append (Cubic.Covers.append paidC0000 paidC0100) (Cubic.Covers.append paidC0200 paidC0300))
#print axioms portionC
end L128.Bound23.Cubic.Data
