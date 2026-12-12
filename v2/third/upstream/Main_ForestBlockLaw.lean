import Main_ForestPanelResidual
import Main_MarkedLottery
open Finset R3Spectral
namespace SparseHalfSuite.Cuts
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y]

def rightLaw (ν : V Y) : V (X⊕Y) := Sum.elim (fun _=>0) ν
def leftMass (u : V X) : V (X⊕Y) := Sum.elim u (fun _=>0)

theorem right_law_probability {ν : V Y} (v : capacities ν) : capacities (rightLaw (X:=X) ν) := by
  refine ⟨?_,?_⟩
  · intro j;cases j with
    | inl a => exact le_rfl
    | inr i => exact v.1 i
  · simpa [rightLaw,Fintype.sum_sum_type] using v.2

theorem right_expectation (ν : V Y) (f : V (X⊕Y)) :
    average (rightLaw ν) f=average ν (fun i=>f (.inr i)) := by
  change (∑ z,rightLaw ν z*f z)=_
  rw [Fintype.sum_sum_type];simp [rightLaw];rfl

theorem right_energy (P : M X) (G : M Y) (R : X→Y→ℝ) (ν : V Y) :
    energy (blockGraph P G R) (rightLaw ν)=energy G ν := by
  unfold energy R4Rounding.cost form row
  simp [rightLaw,blockGraph,Fintype.sum_sum_type]

omit [Fintype X] [Fintype Y] in
theorem normalized_small_shore (π : V X) (ν : V Y) (x y : ℝ) :
    (fun z=>leftMass (Y:=Y) (fun i=>x*π i) z+y*rightLaw ν z)=mixedMass x y π ν := by
  funext z;cases z <;> simp [rightLaw,leftMass,mixedMass]

theorem row_at_mark (P : M X) (G : M Y) (R : X→Y→Bool) (ν : V Y) (a : X) :
    row (blockGraph P G (fun a i=>bit (R a i))) (rightLaw ν) (.inl a)=average ν (fun i=>bit (R a i)) := by
  change (∑ z,blockGraph P G (fun a i=>bit (R a i)) (.inl a) z*rightLaw ν z)=∑ j,ν j*bit (R a j)
  simp only [Fintype.sum_sum_type,rightLaw,Sum.elim_inl,Sum.elim_inr,blockGraph,mul_zero,sum_const_zero,zero_add]
  exact sum_congr rfl (fun j _=>mul_comm _ _)

theorem mark_residual_energy (P : M X) (Q : Y→Y→Bool) (R : X→Y→Bool) (ν : V Y) (a : X) :
    let A := blockGraph P (fun i j=>bit (Q i j)) (fun k j=>bit (R k j))
    let η := rightLaw (X:=X) ν
    energy A (fun z=>η z-neighborMass A η (.inl a) z)=localResidual ν Q R a := by
  intro A η
  let f i := ν i*bit (!(R a i))
  have eq : (fun z=>η z-neighborMass A η (.inl a) z)=rightLaw f := by
    funext z;cases z with
    | inl b => simp [η,rightLaw,neighborMass]
    | inr j => cases h : R a j <;> simp [η,rightLaw,neighborMass,A,blockGraph,f,h,bit]
  rw [eq,right_energy]
  unfold localResidual energy R4Rounding.cost form row pairSum
  rw [Fintype.sum_prod_type];congr 1
  apply sum_congr rfl;intro i _;rw [mul_sum];apply sum_congr rfl;intro j _
  cases h : R a i <;> cases k : R a j <;> simp [neither,f,h,k,bit]
end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.right_law_probability
#print axioms SparseHalfSuite.Cuts.right_expectation
#print axioms SparseHalfSuite.Cuts.right_energy
#print axioms SparseHalfSuite.Cuts.normalized_small_shore
#print axioms SparseHalfSuite.Cuts.row_at_mark
#print axioms SparseHalfSuite.Cuts.mark_residual_energy
