import Main_ColoredMarkedThreshold
import Main_ColoredPurchaseRows
import Main_ColoredSaturatedRows
open Finset R3Spectral
namespace SparseHalfSuite.ColoredCuts
open Cuts Minimum PentagonGluing DegreeReduction
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

def memberPay (B : Finset I) (i : I):ℝ:=if i∈B then 1 else 0
theorem member_mass (w : V I) (S : Finset I) : average w (memberPay S)=value w S:=by
  simp [average,memberPay,value,mul_ite]
omit [Fintype I] in
theorem member_nonneg (S : Finset I) (i : I) : 0≤memberPay S i:=by unfold memberPay;split <;> norm_num
theorem member_unit (S : Finset I) (i : I) : memberPay S i+memberPay Sᶜ i=1:=by by_cases hi : i∈S <;> simp [memberPay,hi]
omit [Fintype I] in
theorem member_le {U S : Finset I} (incl : U⊆S) (i : I) : memberPay U i≤memberPay S i:=by
  by_cases hu : i∈U
  · simp [memberPay,hu,incl hu]
  · simpa [memberPay,hu] using member_nonneg S i
theorem marked_partition {U S : Finset I} (incl : U⊆Sᶜ) (i : I) :
    memberPay S i+memberPay U i+memberPay (Sᶜ\U) i=1:=by
  by_cases x : i∈S
  · have u : i∉U:=fun m=>mem_compl.mp (incl m) x
    simp [memberPay,x,u]
  · by_cases u : i∈U <;> simp [memberPay,x,u]

theorem majority_room (E : I→I→Prop) [DecidableRel E] (S : Finset I) (w : V I) (hw : capacities w)
    (tf : R4Sphere.TF (matrixOf E)) (bad : 0<beta (matrixOf E) w) :
    let U:=majorityMark (matrixOf E) w S
    U⊆Sᶜ ∧ value w U<1/2 ∧ 1/2-value w S<value w (Sᶜ\U) := by
  intro U
  have inside : U⊆Sᶜ:=filter_subset _ _
  have stable:=majority_independent (matrixOf E) tf w hw S
  have ind : Independent E U:=by
    intro i hi j hj edge
    have zero:=stable i hi j hj;simp [matrixOf,edge] at zero
  have small : value w U<1/2 :=lt_of_not_ge (fun h=>bad.not_ge (large_independent hw U ind h))
  have mass : value w S+value w U+value w (Sᶜ\U)=1:=by
    simp_rw [←member_mass,←map_add,show (memberPay S+memberPay U)+memberPay (Sᶜ\U)=(fun _=>1) from funext (marked_partition inside),avg_constant w hw]
  exact ⟨inside,small,by linarith only [mass,small]⟩

end
end SparseHalfSuite.ColoredCuts
#print axioms SparseHalfSuite.ColoredCuts.member_mass
#print axioms SparseHalfSuite.ColoredCuts.member_nonneg
#print axioms SparseHalfSuite.ColoredCuts.member_unit
#print axioms SparseHalfSuite.ColoredCuts.member_le
#print axioms SparseHalfSuite.ColoredCuts.marked_partition
#print axioms SparseHalfSuite.ColoredCuts.majority_room
