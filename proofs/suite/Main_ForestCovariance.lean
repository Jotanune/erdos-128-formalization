import Main_ForestPriceCap
import Main_ForestQuadratic
open Finset R3Spectral
namespace SparseHalfSuite.Cuts
noncomputable section
variable {I : Type} [Fintype I]

/-- Covariance against the crossing price. The price is bounded above only on the high-degree tail. -/
theorem covariance_ceiling (ν d c : V I) (law : capacities ν) {u : ℝ}
    (flip : ∀ i,0<ν i → d i≤c i)
    (tail : ∀ i,0<ν i → average ν d≤d i → c i≤u) :
    let r := average ν d
    let V := average ν (fun i=>(d i-r)^2)
    let k := max 0 (u-r)
    let diff := average ν (fun i=>d i*c i)-r*average ν c-V
    0<diff → 4*diff^2≤k^2*V := by
  intro r V k diff pos
  let n := average ν (fun i=>max 0 (r-d i))
  have sp := negative_part_moment ν d law r
  change 4*n^2+4*(r-r)*n≤V at sp
  simp only [sub_self,mul_zero,zero_mul,add_zero] at sp
  have one i : max 0 (d i-r)=max 0 (r-d i)+d i-r := by
    rcases le_total (d i) r with g|g
    · rw [max_eq_left (by linarith),max_eq_right (by linarith)];ring
    · rw [max_eq_left (a:=0) (b:=r-d i) (by linarith),max_eq_right (by linarith)];ring
  have same : average ν (fun i=>max 0 (d i-r))=n := by
    have e i : ν i*max 0 (d i-r)=ν i*max 0 (r-d i)+ν i*d i-ν i*r := by rw [one];ring
    change (∑ i,ν i*max 0 (d i-r))=n
    simp only [e,sum_sub_distrib,sum_add_distrib,←sum_mul,law.2,one_mul]
    change n+r-r=n;ring
  have point i : ν i*((d i-r)*(c i-d i))≤ν i*(k*max 0 (d i-r)) := by
    rcases (law.1 i).eq_or_lt with z|p
    · simp [←z]
    apply mul_le_mul_of_nonneg_left _ p.le
    rcases le_total (d i) r with low|high
    · rw [max_eq_left (by linarith),mul_zero]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (sub_nonneg.mpr (flip i p))
    · rw [max_eq_right (by linarith),mul_comm k]
      apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr high)
      exact (show c i-d i≤u-r by linarith only [tail i p high,high]).trans (le_max_right _ _)
  have integrated := sum_le_sum (s:=univ) (fun i _=>point i)
  have lhs i : ν i*((d i-r)*(c i-d i)) =
      ν i*(d i*c i)-r*(ν i*c i)-ν i*(d i-r)^2-r*(ν i*d i)+r^2*ν i := by ring
  have rhs i : ν i*(k*max 0 (d i-r))=k*(ν i*max 0 (d i-r)) := by ring
  simp only [lhs,rhs,sum_add_distrib,sum_sub_distrib,←mul_sum,law.2,mul_one] at integrated
  change average ν (fun i=>d i*c i)-r*average ν c-V-r*r+r^2≤k*average ν (fun i=>max 0 (d i-r)) at integrated
  rw [same] at integrated
  change diff-r*r+r^2≤k*n at integrated
  have cap : diff≤k*n := by nlinarith only [integrated]
  have squares := mul_self_le_mul_self pos.le cap
  have spread := mul_le_mul_of_nonneg_left sp (sq_nonneg k)
  nlinarith only [squares,spread]
end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.covariance_ceiling
