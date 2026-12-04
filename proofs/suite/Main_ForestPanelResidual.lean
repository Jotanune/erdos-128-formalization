import Main_ForestDegreeReference
open Finset R3Spectral
namespace SparseHalfSuite.Cuts
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y]

theorem pair_left_charge (ν : V Y) (A : M Y) (f : V Y) :
    pairSum ν (fun i j=>A i j*f i)=average ν (fun i=>row A ν i*f i) := by
  unfold pairSum;rw [Fintype.sum_prod_type]
  change (∑ i,∑ j,ν i*ν j*(A i j*f i))=∑ i,ν i*((∑ j,A i j*ν j)*f i)
  simp_rw [sum_mul,mul_sum];apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;ring

omit [Fintype X] in
theorem panel_residual_formula (ν : V Y) (R : X→Y→Bool) (Q : Y→Y→Bool)
    (sym : ∀ i j,Q i j=Q j i) (triangle : ∀ i j,Q i j=true → ∀ a,¬(R a i=true ∧ R a j=true)) (a : X) :
    let G i j := bit (Q i j)
    let d := row G ν
    let r := pairSum ν G
    localResidual ν Q R a=r/2-average ν (fun i=>d i*bit (R a i)) := by
  intro G d r
  let f i := bit (R a i)
  have pair i j : G i j*neither R a i j=G i j-G i j*f i-G j i*f j := by
    have eq : G j i=G i j := congrArg bit (sym j i)
    rw [eq]
    cases edge : Q i j with
    | false => simp [G,bit,edge]
    | true =>
      have miss := triangle i j edge a
      cases h : R a i <;> cases k : R a j <;> norm_num [edge,bit,neither,G,f,h,k] at miss ⊢
  let H i j := G i j*f i
  have swap := pair_swap ν H
  have charge := pair_left_charge ν G f
  change pairSum ν H=average ν (fun i=>d i*f i) at charge
  have split : pairSum ν (fun i j=>G i j*neither R a i j)=r-pairSum ν H-pairSum ν (fun i j=>H j i) := by
    simp_rw [pair];unfold pairSum r; simp only [mul_sub,sum_sub_distrib];rfl
  change pairSum ν (fun i j=>G i j*neither R a i j)/2=_
  rw [split,swap,charge];ring

theorem panel_residual_average (π : V X) (p : capacities π) (ν : V Y) (R : X→Y→Bool) (Q : Y→Y→Bool)
    (sym : ∀ i j,Q i j=Q j i) (triangle : ∀ i j,Q i j=true → ∀ a,¬(R a i=true ∧ R a j=true)) :
    let G i j := bit (Q i j)
    let d := row G ν
    let W i := average π (fun a=>bit (R a i))
    average π (localResidual ν Q R)=average ν (fun i=>d i*(1/2-W i)) := by
  intro G d W
  let r := pairSum ν G
  let f a i := d i*bit (R a i)
  have defJ : localResidual ν Q R=(fun _=>r/2)-(fun a=>average ν (f a)) := by
    funext a;exact panel_residual_formula ν R Q sym triangle a
  rw [defJ,map_sub,avg_constant π p,avg_swap π ν f]
  dsimp only [f];simp_rw [avg_scale]
  change r/2-average ν (fun i=>d i*W i)=average ν (fun i=>d i*(1/2-W i))
  have id : (fun i=>d i*(1/2-W i))=(fun i=>(1/2)*d i)-(fun i=>d i*W i) := by funext i;change d i*(1/2-W i)=(1/2)*d i-d i*W i;ring
  rw [id,map_sub,avg_scale,←pair_as_row ν G];dsimp only [r];ring
end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.pair_left_charge
#print axioms SparseHalfSuite.Cuts.panel_residual_formula
#print axioms SparseHalfSuite.Cuts.panel_residual_average
