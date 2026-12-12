import Ramp.Location
import Bound23.LedgerC
namespace L128.Bound23.Ramp.Data
open Price Lanes Operator
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
theorem paidC0000 : Ramp.Covers.{u} Central.slab C0000.entries := Ramp.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidC0100 : Ramp.Covers.{u} Central.slab C0100.entries := Ramp.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidC0200 : Ramp.Covers.{u} Central.slab C0200.entries := Ramp.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidC0300 : Ramp.Covers.{u} Central.slab C0300.entries := Ramp.no_entries (List.length_eq_zero_iff.mp (by decide +kernel))
theorem portionC : Ramp.Covers.{u} Central.slab LedgerC.entries :=
  (Ramp.Covers.append (Ramp.Covers.append paidC0000 paidC0100) (Ramp.Covers.append paidC0200 paidC0300))
#print axioms portionC
end L128.Bound23.Ramp.Data
