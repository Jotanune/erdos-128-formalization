import Main_ForestBlockFields
import Main_ForestBoxDual
open Finset R3Spectral
namespace SparseHalfSuite.Cuts
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

theorem normalized_first_fields (P : M X) (G : M Y) (R : X→Y→Bool) (π : V X) (ν : V Y)
    (p : capacities π) (v : capacities ν) {x y : ℝ} (xp : 0<x) (yp : 0<y) :
    let A := blockGraph P G (fun a i=>bit (R a i))
    let w := mixedMass x y π ν
    let ξ := shore w firstShore
    let Z := shore w firstShoreᶜ
    let η z := Z z/y
    let W z := row A ξ z/x
    let l i := average π (fun a=>bit (R a i))
    (∑ z,ξ z)=x ∧ (∑ z,Z z)=y ∧
    energy A η=pairSum ν G/2 ∧ energy A Z=y^2*(pairSum ν G/2) ∧
    average η (row A η)=pairSum ν G ∧
    average η W=average π (fun a=>average ν (fun i=>bit (R a i))) ∧
    ∀ f : ℝ→ℝ→ℝ,average η (fun z=>f (row A η z) (W z))=average ν (fun i=>f (row G ν i) (l i)) := by
  intro A w ξ Z η W l
  obtain ⟨left,right⟩:=first_capacity x y π ν
  change ξ=_ at left
  change Z=_ at right
  have norm : η=rightLaw ν := by
    funext z;change Z z/y=_;rw [right];cases z <;> simp [rightLaw,yp.ne']
  have field := block_price_fields P G R π ν xp
  have cost : energy G ν=pairSum ν G/2 := by rw [pair_as_row];rfl
  have big : energy A η=pairSum ν G/2 := by rw [norm,right_energy,cost]
  have scaled : Z=(fun z=>y*η z) := by funext z;dsimp [η];field_simp
  have mean (f : ℝ→ℝ→ℝ) : average η (fun z=>f (row A η z) (W z))=average ν (fun i=>f (row G ν i) (l i)) := by
    dsimp only [W];rw [norm,left,right_expectation]
    congr 1;funext i;exact congrArg₂ f (field.1 i) (field.2.1 i)
  refine ⟨?_,?_,big,?_,?_,?_,mean⟩
  · rw [left];simp [leftMass,Fintype.sum_sum_type,←mul_sum,p.2]
  · rw [right];simp [rightLaw,Fintype.sum_sum_type,←mul_sum,v.2]
  · rw [scaled];change R4Rounding.cost A (fun z=>y*η z)=_
    rw [R4Rounding.costScale];rw [←big]
  · exact (mean (fun d _=>d)).trans (pair_as_row ν G).symm
  · exact (mean (fun _ z=>z)).trans (avg_swap π ν (fun a i=>bit (R a i))).symm
end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.normalized_first_fields
