import Inertia_ThresholdSlack
import Main_MinCut
open Finset R3Spectral
namespace SparseHalfSuite.Balance
open Cuts
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

def fillBranch (w : V I) (S : Finset I) (r : I) (i : I) :=
  shore w S i+(1/2-∑ j,shore w S j)*atom r i
def branchDirection (v : V I) (S : Finset I) (r : I) (i : I) :=
  shore v S i-(∑ j,shore v S j)*atom r i

theorem affine_branch (w v : V I) (S : Finset I) (r : I) (t : ℝ) :
    fillBranch (fun i=>w i+t*v i) S r=(fun i=>fillBranch w S r i+t*branchDirection v S r i) := by
  have shoreAdd (i : I):shore (fun j=>w j+t*v j) S i=shore w S i+t*shore v S i := by
    by_cases h : i∈S <;> simp [shore,h]
  funext i;unfold fillBranch branchDirection
  simp_rw [shoreAdd,sum_add_distrib,←mul_sum];ring

theorem branch_linear_price (A : M I) (f v : V I) (S : Finset I) (r : I) :
    form A (branchDirection v S r) f=∑ i,shore v S i*(row A f i-row A f r) := by
  have atomPay := atom_row A r f
  unfold form at atomPay ⊢
  simp only [branchDirection,sub_mul,mul_sub,sum_sub_distrib,mul_assoc]
  rw [←mul_sum,atomPay,←sum_mul]

theorem branch_energy_polynomial (A : M I) (sy : symm A) (w v : V I) (S : Finset I) (r : I) (t : ℝ) :
    let f:=fillBranch w S r
    let d:=branchDirection v S r
    energy A (fillBranch (fun i=>w i+t*v i) S r)=energy A f+
      t*(∑ i,shore v S i*(row A f i-row A f r))+t^2*energy A d := by
  intro f d
  rw [affine_branch]
  have pay:=R4Rounding.splitCost A sy f d 1 t
  simp only [one_mul,one_pow] at pay
  rw [form_symm sy,branch_linear_price] at pay
  change energy A (fun i=>f i+t*d i)=_
  linarith only [pay]
end
end SparseHalfSuite.Balance
#print axioms SparseHalfSuite.Balance.affine_branch
#print axioms SparseHalfSuite.Balance.branch_linear_price
#print axioms SparseHalfSuite.Balance.branch_energy_polynomial
