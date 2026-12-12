import Price.Reader
import Price.Location
import Bound23.LedgerC
namespace L128.Bound23.Price.Direct
open Lanes BankData
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
theorem paidC0000 : PaidAt.{u} Central.slab 0 C0000.entries := empty (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidC0100 : PaidAt.{u} Central.slab 0 C0100.entries := empty (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidC0200 : PaidAt.{u} Central.slab 0 C0200.entries := empty (List.length_eq_zero_iff.mp (by decide +kernel))
theorem paidC0300 : PaidAt.{u} Central.slab 0 C0300.entries := empty (List.length_eq_zero_iff.mp (by decide +kernel))
theorem portionC : PaidAt.{u} Central.slab 0 LedgerC.entries :=
  (PaidAt.append (PaidAt.append paidC0000 paidC0100) (PaidAt.append paidC0200 paidC0300))
#print axioms portionC
end L128.Bound23.Price.Direct
