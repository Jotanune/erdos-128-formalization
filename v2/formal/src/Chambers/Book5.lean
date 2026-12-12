import Chambers.Proof5x0
import Chambers.Proof5x16
import Chambers.Proof5x32
import Chambers.Proof5x48
import Chambers.Proof5x64
namespace L128.Bound23.Price.Chambers
set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 8192
theorem certified5 : Certified 5 false bin5 0 66 :=
  ((((basis_checked_0.join basis_checked_16).join basis_checked_32).join basis_checked_48).join basis_checked_64)
theorem fifth_valid_index : ∀ i < 102, fifthIndex[i]?.getD 0 < 66 := by
  intro i hi
  have H : Host.each 102 (fun j => decide (fifthIndex[j]?.getD 0 < 66)) = true := by decide +kernel
  exact of_decide_eq_true ((Host.each_iff.mp H) i hi)

theorem fifth_accept (i : ℕ) (hi : i < 102) : Accept 5 false (fifth i) :=
  certified5 _ (Nat.zero_le _) (fifth_valid_index i hi)
end L128.Bound23.Price.Chambers
#print axioms L128.Bound23.Price.Chambers.certified5
#print axioms L128.Bound23.Price.Chambers.fifth_accept
