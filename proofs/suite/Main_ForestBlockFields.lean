import Main_ForestBlockLaw
open Finset R3Spectral
namespace SparseHalfSuite.Cuts
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y]

def firstShore : Finset (X⊕Y) := univ.filter (fun z=>z.isLeft)

variable [DecidableEq X] [DecidableEq Y]

theorem first_capacity (x y : ℝ) (π : V X) (ν : V Y) :
    shore (mixedMass x y π ν) firstShore=leftMass (fun i=>x*π i) ∧
    shore (mixedMass x y π ν) firstShoreᶜ=rightLaw (fun i=>y*ν i) := by
  constructor <;> funext z <;> cases z <;> simp [firstShore,shore,mixedMass,leftMass,rightLaw]

omit [DecidableEq X] [DecidableEq Y] in
theorem left_energy (P : M X) (G : M Y) (R : X→Y→ℝ) (π : V X) :
    energy (blockGraph P G R) (leftMass π)=energy P π := by
  unfold energy R4Rounding.cost form row
  simp [leftMass,blockGraph,Fintype.sum_sum_type]

theorem first_shore_cost (P : M X) (Q : M Y) (R : X→Y→ℝ) (π : V X) (ν : V Y) (x y : ℝ) :
    insideCost (blockGraph P Q R) (mixedMass x y π ν) firstShore=
      x^2*pairSum π P/2+y^2*pairSum ν Q/2 := by
  classical
  unfold insideCost;rw [(first_capacity x y π ν).1,(first_capacity x y π ν).2,left_energy,right_energy]
  unfold energy;rw [R4Rounding.costScale,R4Rounding.costScale,pair_as_row,pair_as_row]
  change x^2*(form P π π/2)+y^2*(form Q ν ν/2)=x^2*form P π π/2+y^2*form Q ν ν/2;ring

omit [DecidableEq X] [DecidableEq Y] in
theorem block_price_fields (P : M X) (Q : M Y) (R : X→Y→Bool) (π : V X) (ν : V Y)
    {x : ℝ} (xp : 0<x) :
    let A := blockGraph P Q (fun a i=>bit (R a i))
    let ξ := leftMass (Y:=Y) (fun a=>x*π a)
    let η := rightLaw (X:=X) ν
    (∀ i,row A η (.inr i)=row Q ν i) ∧
    (∀ i,row A ξ (.inr i)/x=average π (fun b=>bit (R b i))) ∧
    ∀ a,row A ξ (.inl a)=x*row P π a := by
  intro A ξ η
  refine ⟨fun i=>?_,fun i=>?_,fun a=>?_⟩
  · simp [A,η,blockGraph,rightLaw,row,Fintype.sum_sum_type]
  · apply (div_eq_iff xp.ne').mpr
    change (∑ z,A (.inr i) z*ξ z)=(∑ a,π a*bit (R a i))*x
    simp only [A,ξ,blockGraph,leftMass,Fintype.sum_sum_type,Sum.elim_inr,Sum.elim_inl,mul_zero,sum_const_zero,add_zero,sum_mul]
    exact sum_congr rfl (fun a _=>by ring)
  · change (∑ z,A (.inl a) z*ξ z)=x*∑ b,P a b*π b
    simp only [A,ξ,blockGraph,leftMass,Fintype.sum_sum_type,Sum.elim_inr,Sum.elim_inl,mul_zero,sum_const_zero,add_zero,mul_sum]
    exact sum_congr rfl (fun b _=>by ring)

omit [DecidableEq X] [DecidableEq Y] in
theorem block_physical_price (P : M X) (Q : M Y) (R : X→Y→Bool) (π : V X) (ν : V Y)
    (x y : ℝ) :
    let A := blockGraph P Q (fun a i=>bit (R a i))
    let ξ := leftMass (Y:=Y) (fun a=>x*π a)
    let η := rightLaw (X:=X) ν
    form A ξ (fun z=>y*η z)=x*y*average π (fun a=>average ν (fun i=>bit (R a i))) := by
  intro A ξ η
  change (∑ z,ξ z*(∑ k,A z k*(y*η k)))=x*y*(∑ a,π a*(∑ i,ν i*bit (R a i)))
  simp only [ξ,η,A,leftMass,rightLaw,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,blockGraph,
    zero_mul,mul_zero,sum_const_zero,zero_add,add_zero,mul_sum]
  apply sum_congr rfl;intro a _;apply sum_congr rfl;intro i _;ring
end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.first_capacity
#print axioms SparseHalfSuite.Cuts.left_energy
#print axioms SparseHalfSuite.Cuts.first_shore_cost
#print axioms SparseHalfSuite.Cuts.block_price_fields
#print axioms SparseHalfSuite.Cuts.block_physical_price
