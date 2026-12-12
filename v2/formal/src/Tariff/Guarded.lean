import Tariff.Guard0
import Tariff.Guard1
import Tariff.Guard2
import Tariff.Guard3

namespace L128.Tariff
open Erdos128 Finset Colours
open scoped Classical
noncomputable section
set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
universe u

theorem guard_step (n : ℕ) (h : ((codes.drop n).take 84).all Tag.verified = true)
    (ht : (codes.drop (n+84)).all Tag.verified = true) :
    (codes.drop n).all Tag.verified = true := by
  conv_lhs => rw [←List.take_append_drop 84 (codes.drop n)]
  rw [List.all_append,h,List.drop_drop,ht,Bool.and_self]

theorem guarded : codes.all Tag.verified = true :=
  guard_step 0 guard0 (guard_step 84 guard1 (guard_step 168 guard2 guard3))

end
end L128.Tariff
#check L128.Tariff.guarded
#print axioms L128.Tariff.guarded
