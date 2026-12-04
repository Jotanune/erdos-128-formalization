import Main_Cuts
import Main_PriceDual
open Finset R3Spectral
namespace SparseHalfSuite.Cuts
noncomputable section
variable {I Ω : Type} [Fintype I] [DecidableEq I] [Fintype Ω]

/-- Every realization has two complementary capacity vectors, with the larger side first.
The random cuts may share vertices or come from a degree-biased reference law. -/
theorem random_cut_conversion (A : M I) (sy : symm A) (w : V I) {T : ℝ} (t0 : 0≤T)
    (bad : T≤beta A w) (π : V Ω) (prob : capacities π) (s t : Ω→V I) (z : V Ω)
    (s0 : ∀ a i,0≤s a i) (tpos : ∀ a i,0≤t a i) (split : ∀ a,(fun i=>s a i+t a i)=w)
    (z0 : ∀ a,0≤z a) (ms : ∀ a,∑ i,s a i=(1+z a)/2) (mt : ∀ a,∑ i,t a i=(1-z a)/2) :
    let m := average π z
    let cost := average π (fun a=>energy A (s a)+energy A (t a))
    2*T≤cost+(energy A w-4*T)*m-2*T*m^2 := by
  let m := average π z
  let P := energy A w
  let C a := energy A (s a)+energy A (t a)
  have point a : 2*T≤C a+(P-4*T)*z a-2*T*(z a)^2 := by
    have pay := (lottery A sy (s a) (t a) (z a) (z0 a) (s0 a) (tpos a) (ms a) (mt a)).2.2.2
    rw [split a] at pay
    have scaled := (le_div_iff₀ (show 0<2*(1+z a)^2 from mul_pos (by norm_num) (pow_pos (by linarith [z0 a]) 2))).mp (bad.trans pay)
    dsimp [C,P];linarith only [scaled]
  have budget := sum_le_sum (s:=univ) (fun a _=>mul_le_mul_of_nonneg_left (point a) (prob.1 a))
  have var := sum_nonneg (s:=univ) (fun a _=>mul_nonneg (prob.1 a) (sq_nonneg (z a-m)))
  have mean : (∑ a,π a*z a)=m := rfl
  have move a : π a*(C a+(P-4*T)*z a-2*T*(z a)^2)=π a*C a+(π a*z a)*(P-4*T)-(π a*(z a)^2)*(2*T) := by ring
  have expand a : π a*(z a-m)^2=π a*(z a)^2-(π a*z a)*(2*m)+π a*m^2 := by ring
  simp_rw [move] at budget;simp_rw [expand] at var
  simp only [sum_sub_distrib,sum_add_distrib,←sum_mul,prob.2,one_mul,mean] at budget var
  have variance : m^2≤∑ a,π a*(z a)^2 := by linarith only [var]
  have tax := mul_le_mul_of_nonneg_right variance (by linarith : 0≤2*T)
  change 2*T≤(∑ a,π a*C a)+(P-4*T)*m-2*T*m^2
  linarith only [budget,tax]

theorem capped_skew {m U C P T : ℝ} (t0 : 0<T) (m0 : 0≤m) (bounded : m≤U)
    (necessary : 2*T≤C+(P-4*T)*m-2*T*m^2) :
    let b := min U (max 0 (P-4*T)/(4*T))
    2*T≤C+max 0 (P-4*T)*b-2*T*b^2 := by
  let a := max 0 (P-4*T)
  let v := a/(4*T)
  have ax : a=4*T*v := by dsimp [v];field_simp
  have mcap := mul_le_mul_of_nonneg_right (le_max_right 0 (P-4*T)) m0
  change 2*T≤C+a*min U v-2*T*(min U v)^2
  by_cases less : U≤v
  · rw [min_eq_left less]
    have g := mul_nonneg (sub_nonneg.mpr bounded) (by linarith : 0≤2*v-U-m)
    have scaled := mul_nonneg (by linarith : 0≤2*T) g
    nlinarith only [scaled,necessary,mcap,congrArg (fun x=>x*(U-m)) ax]
  · rw [min_eq_right (le_of_not_ge less)]
    have scaled := mul_nonneg (by linarith : 0≤2*T) (sq_nonneg (v-m))
    nlinarith only [scaled,necessary,mcap,congrArg (fun x=>x*(v-m)) ax]
end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.random_cut_conversion
#print axioms SparseHalfSuite.Cuts.capped_skew
