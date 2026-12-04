import Rigidity_VegaEnvelope
import HalfStability
open Finset R3Spectral
namespace SparseHalfSuite.Graphon.Vega
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

/-- The regulator lives on the present types, so no degree inequality is
applied to a deleted type. The six marked coordinates are the outer cycle. -/
theorem six_row_budget (A : M I) (sy : symm A) (w Ω : V I) (hw : capacities w) (positive : ∀ i,0≤Ω i)
    (S : Finset I) (six : S.card=6) {k L z ε : ℝ}
    (total : ∑ i,Ω i=3*k-1) (flat : ∀ i,row A Ω i=k) (ex : ∀ i∈S,L≤Ω i)
    (low : ∀ i,1/3-ε≤row A w i) (hi : ∀ i,row A w i≤1/3+ε)
    (centres : (∑ i∈S,(row A w i-1/3))=z) :
    L*(z+6*ε)≤1/3+ε*(3*k-1) ∧ k≤(1/3+ε)*(3*k-1) := by
  let t (i : I):=row A w i-1/3
  have bil : form A Ω w=k := by
    rw [form_symm sy];unfold form;simp_rw [flat];rw [←sum_mul,hw.2,one_mul]
  have pay : (∑ i,Ω i*t i)=1/3 := by
    dsimp [t];simp_rw [mul_sub];rw [sum_sub_distrib,←sum_mul,total]
    change form A Ω w-_=1/3;rw [bil];ring
  have full : (∑ i,Ω i*(t i+ε))=1/3+ε*(3*k-1) := by
    simp_rw [mul_add];rw [sum_add_distrib,pay,←sum_mul,total];ring
  have nn i : 0≤t i+ε := by dsimp [t];linarith only [low i]
  have part := Finset.sum_le_sum (s:=S) (fun i hi=>mul_le_mul_of_nonneg_right (ex i hi) (nn i))
  have all := Finset.sum_le_univ_sum_of_nonneg (s:=S) (f:=fun i=>Ω i*(t i+ε)) (fun i=>mul_nonneg (positive i) (nn i))
  have marked : (∑ i∈S,L*(t i+ε))=L*(z+6*ε) := by
    rw [←mul_sum,sum_add_distrib];change L*((∑ i∈S,(row A w i-1/3))+_)=_
    rw [centres,sum_const,six];simp [nsmul_eq_mul]
  have upper := sum_le_sum (s:=univ) (fun i _=>mul_le_mul_of_nonneg_left (hi i) (positive i))
  change form A Ω w≤_ at upper
  rw [←sum_mul,total,bil] at upper
  exact ⟨marked ▸ full ▸ part.trans all,by linarith only [upper]⟩

theorem uniform_centre_mass {d k z ε : ℝ} (order : 2≤d) (top : k≤9*d-6) (en : 0≤ε)
    (budget : (3*d-4)*(z+6*ε)≤1/3+ε*(3*k-1)) :
    z≤1/(9*d-12)+12*ε := by
  have L : 0<3*d-4 := by linarith
  have coeff : 3*k-1-18*(3*d-4)≤0 := by linarith
  have pay := mul_nonpos_of_nonneg_of_nonpos en coeff
  have guard : z*(9*d-12)≤1+12*ε*(9*d-12) := by nlinarith only [budget,pay]
  have den : 0<9*d-12 := by linarith
  have small : z-12*ε≤1/(9*d-12) := (le_div_iff₀ den).mpr (by nlinarith only [guard])
  linarith only [small]

theorem uniform_order {d : ℕ} {k ε : ℝ} (top : k≤9*(d:ℝ)-6) (en : 0≤ε) (tiny : ε≤1/1000000)
    (reg : k≤(1/3+ε)*(3*k-1)) : 1000≤d := by
  by_contra! h
  have n : (d:ℝ)≤999 := by exact_mod_cast (show d≤999 by omega)
  have bound : 3*k-1≤26954 := by linarith only [top,n]
  nlinarith only [reg,mul_le_mul_of_nonneg_left bound en,tiny]

omit [DecidableEq I] in
theorem near_third_cost {A : M I} (sy : symm A) (nn : ∀ i j,0≤A i j) (one : ∀ i j,A i j≤1)
    {w v : V I} (hw : capacities w) (hv : capacities v) {d : ℕ} (big : 1000≤d) {z ε : ℝ}
    (tiny : ε≤1/1000000) (centres : z≤1/(9*(d:ℝ)-12)+12*ε)
    (distance : (∑ i,|w i-v i|)≤8*z+38*ε) (paired : beta A v≤81/4175) :
    beta A w≤14752701683/750498000000 ∧ (14752701683/750498000000:ℝ)<59/3000 ∧ (59/3000:ℝ)<23/1152 := by
  have d0 : (1000:ℝ)≤(d:ℝ) := by exact_mod_cast big
  have rate : 1/(9*(d:ℝ)-12)≤1/8988 := one_div_le_one_div_of_le (by norm_num) (by linarith only [d0])
  have gap:=(le_abs_self (beta A w-beta A v)).trans (beta_lipschitz sy nn one hw hv)
  exact ⟨by linarith only [gap,distance,paired,centres,rate,tiny],by norm_num,by norm_num⟩
end
end SparseHalfSuite.Graphon.Vega
#print axioms SparseHalfSuite.Graphon.Vega.six_row_budget
#print axioms SparseHalfSuite.Graphon.Vega.uniform_centre_mass
#print axioms SparseHalfSuite.Graphon.Vega.uniform_order
#print axioms SparseHalfSuite.Graphon.Vega.near_third_cost
