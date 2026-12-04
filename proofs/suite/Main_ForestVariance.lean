import Main_SiteMoments
open Finset R3Spectral
namespace SparseHalfSuite.Cuts
noncomputable section
variable {I : Type} [Fintype I]

theorem negative_part_moment (ν d : V I) (law : capacities ν) (q : ℝ) :
    let r := ∑ i,ν i*d i
    let n := ∑ i,ν i*max 0 (q-d i)
    4*n^2+4*(r-q)*n≤∑ i,ν i*(d i-r)^2 := by
  intro r n
  let m := ∑ i,ν i*|d i-q|
  have abs_id (i : I) : |d i-q|=d i-q+2*max 0 (q-d i) := by
    by_cases h : q≤d i
    · rw [abs_of_nonneg (by linarith),max_eq_left (by linarith)];ring
    · rw [abs_of_nonpos (by linarith),max_eq_right (by linarith)];ring
  have total : m=r-q+2*n := by
    have term (i : I) : ν i*|d i-q|=ν i*d i-q*ν i+2*(ν i*max 0 (q-d i)) := by rw [abs_id];ring
    dsimp [m,r,n];simp only [term,sum_add_distrib,sum_sub_distrib,←mul_sum,law.2,mul_one]
  have spread := sum_nonneg (s:=univ) (fun i _=>mul_nonneg (law.1 i) (sq_nonneg (|d i-q|-m)))
  have rearrange (i : I) : ν i*(|d i-q|-m)^2=ν i*(d i-r)^2+2*(r-q)*(ν i*d i)+
      (q^2-r^2)*ν i-2*m*(ν i*|d i-q|)+m^2*ν i := by
    rw [sub_sq, sq_abs];ring
  simp only [rearrange,sum_add_distrib,sum_sub_distrib,←mul_sum,law.2,mul_one] at spread
  change 0≤(∑ i,ν i*(d i-r)^2)+2*(r-q)*r+(q^2-r^2)-2*m*m+m^2 at spread
  rw [total] at spread;nlinarith only [spread]

theorem variance_purchase (A : M I) (sy : symm A) (ν : V I) (law : capacities ν)
    (p q k μ s : ℝ) (k0 : 0≤k) (pq : p+q=1) (coef : s*q=μ-k*p^2) (q0 : 0<q)
    (low : ∀ i,row A ν i≤q → form A (neighborMass A ν i) ν≤μ-k*(1-row A ν i)^2)
    (high : ∀ i,q≤row A ν i → form A (neighborMass A ν i) ν≤row A ν i*(μ-k*p^2)/q) :
    let d := row A ν
    let r := ∑ i,ν i*d i
    let n := ∑ i,ν i*max 0 (q-d i)
    let B := max 0 (s-2*k*p)
    0≤n ∧ (∑ i,ν i*(d i-r)^2)≤r*(s-r)+B*n ∧ 4*n^2+(4*(r-q)-B)*n≤r*(s-r) := by
  intro d r n B
  let v i := max 0 (q-d i)
  have vn i : 0≤v i := le_max_left _ _
  have bound := averaged_variance A sy ν law p q k μ s pq coef q0 low high
  have top i : (s-2*k*p)*v i-k*(v i)^2≤B*v i := by
    have line := mul_le_mul_of_nonneg_right (le_max_right 0 (s-2*k*p)) (vn i)
    linarith only [line,mul_nonneg k0 (sq_nonneg (v i))]
  have sum := sum_le_sum (s:=univ) (fun i _=>mul_le_mul_of_nonneg_left (top i) (law.1 i))
  have fact i : ν i*(B*v i)=B*(ν i*v i) := by ring
  simp only [fact,←mul_sum] at sum
  change (∑ i,ν i*((s-2*k*p)*v i-k*(v i)^2))≤B*n at sum
  have var : (∑ i,ν i*(d i-r)^2)≤r*(s-r)+B*n := bound.trans (add_le_add_left sum _)
  have floor := negative_part_moment ν d law q
  exact ⟨sum_nonneg (fun i _=>mul_nonneg (law.1 i) (vn i)),var,by nlinarith only [floor,var]⟩
end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.negative_part_moment
#print axioms SparseHalfSuite.Cuts.variance_purchase
