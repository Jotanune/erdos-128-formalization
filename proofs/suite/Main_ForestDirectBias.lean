import Main_ForestSquaredMoments
open Finset R3Spectral
namespace SparseHalfSuite.Cuts
noncomputable section
variable {I : Type} [Fintype I]

/-- At a site above half price only the positive part is charged.
The degree mass of those sites is at most the unoriented shore energy. -/
theorem forest_direct_bias (ν d W : V I) (law : capacities ν) (dn : ∀ i,0≤d i)
    {q k h t C μ : ℝ} (kn : 0≤k) (hp : 0<h)
    (tail : ∀ i,d i*h*W i≤d i*(h-t)+C*max 0 (q-d i)-k*(max 0 (q-d i))^2)
    (heavy : average ν (fun i=>if 1/2<W i then d i else 0)≤μ) :
    let n := average ν (fun i=>max 0 (q-d i))
    let J := average ν (fun i=>d i*(1/2-W i))
    let P := (μ*max 0 (h/2-t)+max 0 C*n)/h
    average ν (fun i=>d i*|2*W i-1|)≤4*P+2*J := by
  intro n J P
  let z i := max 0 (q-d i)
  let bias i := max 0 (W i-1/2)
  let hi i := if 1/2<W i then d i else 0
  let B := max 0 (h/2-t)
  let G := max 0 C
  have bound i : h*(d i*bias i)≤B*hi i+G*z i := by
    have zp : 0≤z i := le_max_left _ _
    by_cases large : 1/2<W i
    · have corr := mul_le_mul_of_nonneg_right (le_max_right 0 C) zp
      have degree := mul_le_mul_of_nonneg_right (le_max_right 0 (h/2-t)) (dn i)
      have save := mul_nonneg kn (sq_nonneg (z i))
      simp only [bias,max_eq_right (sub_nonneg.mpr large.le),hi,if_pos large]
      change _≤max 0 (h/2-t)*d i+max 0 C*z i
      have site : d i*h*W i≤d i*(h-t)+C*z i-k*(z i)^2 := tail i
      linarith only [site,corr,degree,save]
    · simp only [bias,max_eq_left (sub_nonpos.mpr (le_of_not_gt large)),hi,if_neg large,mul_zero,zero_add]
      exact mul_nonneg (le_max_left _ _) zp
  let a := average ν (fun i=>d i*bias i)
  have pay := sum_le_sum (s:=univ) (fun i _=>mul_le_mul_of_nonneg_left (bound i) (law.1 i))
  have L (i : I) : ν i*(h*(d i*bias i))=h*(ν i*(d i*bias i)) := by ring
  have R (i : I) : ν i*(B*hi i+G*z i)=B*(ν i*hi i)+G*(ν i*z i) := by ring
  simp only [L,R,sum_add_distrib,←mul_sum] at pay
  change h*a≤B*average ν hi+G*n at pay
  have upper : a≤P := (le_div_iff₀ hp).mpr (by
    have paid := mul_le_mul_of_nonneg_left heavy (show 0≤B from le_max_left _ _)
    change B*average ν hi≤B*μ at paid
    change a*h≤μ*B+G*n;linarith only [pay,paid])
  have eq i : ν i*(d i*|2*W i-1|)=4*(ν i*(d i*bias i))+2*(ν i*(d i*(1/2-W i))) := by
    by_cases positive : 1/2≤W i
    · rw [abs_of_nonneg (by linarith only [positive])];simp only [bias,max_eq_right (sub_nonneg.mpr positive)];ring
    · rw [abs_of_nonpos (by linarith only [lt_of_not_ge positive])];simp only [bias,max_eq_left (sub_nonpos.mpr (le_of_not_ge positive))];ring
  change (∑ i,ν i*(d i*|2*W i-1|))≤_
  simp only [eq,sum_add_distrib,←mul_sum];change 4*a+2*J≤_;linarith only [upper]
end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.forest_direct_bias
