import Main_DegreePurity
import Main_MarkedBill
open Finset R3Spectral
namespace SparseHalfSuite.Cuts
open PentagonGluing
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y]

def degreeLaw (ν d : V Y) (r : ℝ) (i : Y) := ν i*d i/r
def localResidual (ν : V Y) (Q : Y→Y→Bool) (R : X→Y→Bool) (a : X) :=
  pairSum ν (fun i j=>bit (Q i j)*neither R a i j)/2

theorem pair_as_row (ν : V Y) (A : M Y) : pairSum ν A=average ν (row A ν) := by
  unfold pairSum;rw [Fintype.sum_prod_type]
  change (∑ i,∑ j,ν i*ν j*A i j)=∑ i,ν i*(∑ j,A i j*ν j)
  simp_rw [mul_sum];apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;ring

theorem degree_law (ν d : V Y) (vn : ∀ i,0≤ν i) (dn : ∀ i,0≤d i) {r : ℝ}
    (mass : average ν d=r) (rp : 0<r) : capacities (degreeLaw ν d r) := by
  refine ⟨fun i=>div_nonneg (mul_nonneg (vn i) (dn i)) rp.le,?_⟩
  simp only [degreeLaw,div_eq_mul_inv,←sum_mul]
  change average ν d*r⁻¹=1;rw [mass,mul_inv_cancel₀ rp.ne']

theorem degree_law_pair (ν d : V Y) (r : ℝ) (F : M Y) :
    average (degreeLaw ν d r) (fun u=>average ν (F u))=
      pairSum ν (fun u v=>d u*F u v)/r := by
  change (∑ u,(ν u*d u/r)*(∑ v,ν v*F u v))= (∑ e : Y×Y,ν e.1*ν e.2*(d e.1*F e.1 e.2))/r
  rw [Fintype.sum_prod_type];simp only [div_eq_mul_inv,sum_mul,mul_sum]
  apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;ring

theorem mean_root_residual (π : V X) (ν : V Y) (Q : Y→Y→Bool) (R : X→Y→Bool) :
    average π (localResidual ν Q R)=pairSum ν (fun i j=>bit (Q i j)*average π (fun a=>neither R a i j))/2 := by
  let v : V (Y×Y) := productLaw ν ν
  let e (a : X) (z : Y×Y) := bit (Q z.1 z.2)*neither R a z.1 z.2
  have one a : localResidual ν Q R a=(1/2)*average v (e a) := by
    change (∑ z : Y×Y,ν z.1*ν z.2*e a z)/2=(1/2)*∑ z : Y×Y,ν z.1*ν z.2*e a z;ring
  have expand : average π (localResidual ν Q R)=(1/2)*average v (fun z=>average π (fun a=>e a z)) := by
    rw [show localResidual ν Q R=(fun a=>(1/2)*average v (e a)) from funext one,avg_scale,avg_swap]
  rw [expand];dsimp only [e];simp_rw [avg_scale]
  change (1/2)*(∑ z : Y×Y,ν z.1*ν z.2*_)=(∑ z : Y×Y,ν z.1*ν z.2*_)/2;ring

omit [Fintype X] in
theorem root_residual_equals (ν : V Y) (Q : Y→Y→Bool) (R : X→Y→Bool)
    (disjoint : ∀ i j,Q i j=true → ∀ a,¬(R a i=true ∧ R a j=true)) (a : X) :
    pairSum ν (fun i j=>bit (Q i j)-bit (across Q (R a) i j))/2=localResidual ν Q R a := by
  have one i j : bit (Q i j)-bit (across Q (R a) i j)=bit (Q i j)*neither R a i j := by
    cases edge : Q i j with
    | false => simp [edge,bit,across]
    | true =>
      have miss := disjoint i j edge a
      cases h : R a i <;> cases k : R a j <;> norm_num [edge,bit,across,neither,h,k] at miss ⊢
  simp_rw [one];rfl
end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.pair_as_row
#print axioms SparseHalfSuite.Cuts.degree_law
#print axioms SparseHalfSuite.Cuts.degree_law_pair
#print axioms SparseHalfSuite.Cuts.mean_root_residual
#print axioms SparseHalfSuite.Cuts.root_residual_equals
