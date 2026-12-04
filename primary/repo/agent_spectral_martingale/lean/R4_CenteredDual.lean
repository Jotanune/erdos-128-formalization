import R4_SphereContinuity
open Finset R3Spectral
namespace R4Dual
variable {ι : Type} [Fintype ι] [DecidableEq ι]
theorem penaltyTransfer (A : M ι) (sym : symm A) (c μ : ℝ)
    (ray : ∀ v ∈ stdSimplex ℝ ι, ∃ z : V ι, (∑ i, v i*(z i)^2)=1 ∧
       form A (fun i => v i*z i) (fun i => v i*z i)+(∑ i, v i*row A v i*(z i)^2)+μ*(∑ i,v i*z i)^2≤c)
    (w : V ι) (hw : w∈stdSimplex ℝ ι) (d : V ι)
    (dual : ∀ y : V ι, 0≤form A y y+∑ i, d i*(y i)^2 + μ*(∑ i,y i)^2) :
    form (diagShift A d) w w≤c := by
  have hs : symm (diagShift A d) := by
    intro i j
    by_cases h : i=j
    · subst j; rfl
    · simp [diagShift,h,Ne.symm h,sym i j]
  obtain ⟨v,hv,up,station⟩ := simplex_stationary _ hs w hw
  obtain ⟨z,mass,cheap⟩ := ray v hv
  have id : (∑ i, v i*row A v i*(z i)^2) =
      form (diagShift A d) v v + ∑ i,d i*(v i*z i)^2 := by
    calc
      _ = ∑ i,(form (diagShift A d) v v*(v i*(z i)^2)+d i*(v i*z i)^2) := by
        apply Finset.sum_congr rfl
        intro i _
        have eq := station i
        rw [row_shift] at eq
        linear_combination -(z i)^2 * eq
      _ = _ := by rw [Finset.sum_add_distrib,← Finset.mul_sum,mass,mul_one]
  rw [id] at cheap
  linarith only [cheap,dual (fun i => v i*z i),up]
/-- Projected PSD extends to an honest full PSD correction. The linear
functional of y in parentheses is the second vector in the symmetric
rank-two multiplier for the constraint X a = 0. -/
theorem projectionDual (C : M ι) (sym : symm C) (a : V ι) (unit : (∑ i,(a i)^2)=1)
    (tangent : ∀ y : V ι,(∑ i,a i*y i)=0 → 0≤form C y y) (y : V ι) :
    0≤form C y y+2*(∑ i,a i*y i)*(-form C y a+(form C a a/2)*(∑ i,a i*y i)) := by
  let t:=∑ i,a i*y i
  have ortho : (∑ i,a i*(1*y i+(-t)*a i))=0:=by
    calc
      _ = (∑ i,a i*y i)-t*(∑ i,(a i)^2) := by
        simp only [Finset.mul_sum,←Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl;intro i _;ring
      _ = 0 := by rw [unit];change t-t*1=0;ring
  have nonneg:=tangent _ ortho
  rw [form_add_left,form_add_right,form_add_right,form_symm sym a y] at nonneg
  change 0≤form C y y+2*t*(-form C y a+form C a a/2*t)
  linarith only [nonneg]

theorem gramWeakDual {J : Type} [Fintype J] (A : M ι) (d w : V ι) (Y : J → V ι)
    (center : ∀ k,∑ i,Y k i=0) (norms : ∀ i,∑ k,(Y k i)^2=(w i)^2)
    (psd : ∀ y : V ι,(∑ i,y i)=0 → 0≤form A y y+∑ i,d i*(y i)^2) :
    form A w w-(∑ i,d i*(w i)^2) ≤ form A w w+∑ k,form A (Y k) (Y k) := by
  have p := Finset.sum_nonneg (s:=Finset.univ) (fun k _=>psd (Y k) (center k))
  rw [Finset.sum_add_distrib] at p
  have sumD : (∑ k,∑ i,d i*(Y k i)^2)=∑ i,d i*(w i)^2 := by
    rw [Finset.sum_comm];simp_rw [←Finset.mul_sum,norms]
  rw [sumD] at p
  linarith
theorem finitePenaltyFails (μ : ℝ) : ∃ t : ℝ,4*t+μ*t^2<0 := by
  have h : 0<1+|μ|:=by linarith [abs_nonneg μ]
  refine ⟨-(1+|μ|)⁻¹,?_⟩
  have neg : -4*(1+|μ|)+μ<0:=by linarith [le_abs_self μ,abs_nonneg μ]
  calc
    _ = (-4*(1+|μ|)+μ)/(1+|μ|)^2 := by field_simp [h.ne'];ring
    _ < 0 := div_neg_of_neg_of_pos neg (sq_pos_of_pos h)

theorem freshFailsToCenter : (fresh 1 1+fresh 1 1+fresh 1 (-2))/3=2/5 := by norm_num [fresh]
#print axioms projectionDual
#print axioms gramWeakDual
#print axioms finitePenaltyFails
#print axioms freshFailsToCenter
#print axioms penaltyTransfer
end R4Dual
