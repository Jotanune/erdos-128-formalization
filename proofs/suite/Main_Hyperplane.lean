import Main_SignLaw
import R3_MomentRegime
open Finset R3Spectral
namespace SparseHalfSuite.SignLaw
open OddRepair
noncomputable section
variable {I Ω : Type} [Fintype I] [DecidableEq I] [Fintype Ω]

/-- Pair correlations of the finite sign law induced by the random hyperplane. -/
def Angular (p : Ω→ℝ) (s : Ω→V I) (X : M I) : Prop :=
  ∀ i j,covariance p s i j=(2/Real.pi)*Real.arcsin (X i j)

/-- The scalar approximation ratio in the published angular rounding theorem. -/
def GWRatio : Prop := ∀ t : ℝ,-1≤t → t≤1 →
  (2/Real.pi)*Real.arcsin t≤1-439/500+(439/500)*t

omit [DecidableEq I] in
theorem pair_linear (B X : M I) (c d : ℝ) :
    pair B (fun i j=>c+d*X i j)=c*pair B (fun _ _=>1)+d*pair B X := by
  unfold pair
  simp only [mul_sum,←sum_add_distrib,mul_one]
  apply sum_congr rfl;intro i _
  apply sum_congr rfl;intro j _;ring

omit [DecidableEq I] in
theorem weights_total (A : M I) (w : V I) : pair (weights A w) (fun _ _=>1)=form A w w := by
  simp only [pair,weights,form,row,mul_sum,mul_one]
  apply sum_congr rfl;intro i _
  apply sum_congr rfl;intro j _;ring

theorem angular_budget (A : M I) (sy : symm A) (nn : ∀ i j,0≤A i j)
    {w : V I} (hw : capacities w) {X : M I} (xc : X∈corr) {p : Ω→ℝ} (hp : capacities p)
    (s : Ω→V I) (signs : ∀ a i,s a i=1 ∨ s a i= -1) (law : Angular p s X) (gw : GWRatio) :
    2*beta A w≤(1-439/500)*energy A w+(439/500)*gramCost A w X/2+
      energy A w*Real.sqrt (avg p (fun a=>|moment w (s a)|^2)) := by
  let B := weights A w
  let P := form A w w/2
  let m := fun a=>|moment w (s a)|
  have nnB i j : 0≤B i j := mul_nonneg (mul_nonneg (nn i j) (hw.1 i)) (hw.1 j)
  have corrBound : pair B (covariance p s)≤pair B (fun i j=>1-439/500+(439/500)*X i j) :=
    sum_le_sum (fun i _=>sum_le_sum (fun j _=>mul_le_mul_of_nonneg_left
      ((law i j).le.trans (gw _ (corr_entry xc i j).1 (corr_entry xc i j).2)) (nnB i j)))
  rw [pair_linear,weights_total] at corrBound
  have P0 : 0≤P := by
    change 0≤form A w w/2
    rw [←weights_total]
    exact div_nonneg (sum_nonneg (fun i _=>sum_nonneg (fun j _=>mul_nonneg (nnB i j) zero_le_one))) (by norm_num)
  let t (a : Ω) := pair B (fun i j=>s a i*s a j)
  have det a : 2*beta A w≤(form A w w+t a)/4+P*m a := sample_budget A sy nn hw (s a) (signs a)
  have avgb := sum_le_sum (s:=univ) (fun a _=>mul_le_mul_of_nonneg_left (det a) (hp.1 a))
  have split a : p a*((form A w w+t a)/4+P*m a)=
      (form A w w/4)*p a+(1/4)*(p a*t a)+P*(p a*m a) := by ring
  simp only [split,sum_add_distrib,←sum_mul,←mul_sum,hp.2,one_mul,mul_one] at avgb
  have prices := avg_pairs p s B
  change avg p t=_ at prices
  have absBound := mul_le_mul_of_nonneg_left (rms p m hp) P0
  change 2*beta A w≤_+1/4*avg p t+P*avg p m at avgb
  rw [prices] at avgb
  change 2*beta A w≤(1-439/500)*P+439/500*gramCost A w X/2+P*Real.sqrt (avg p (fun a=>(m a)^2))
  rw [gram_expansion]
  dsimp only [P,B] at *
  linarith only [avgb,corrBound,absBound]

theorem additive_window (A : M I) (sy : symm A) (nn : ∀ i j,0≤A i j)
    {w : V I} (hw : capacities w) {X : M I} (xc : X∈corr) {p : Ω→ℝ} (hp : capacities p)
    (s : Ω→V I) (signs : ∀ a i,s a i=1 ∨ s a i= -1) (law : Angular p s X) (gw : GWRatio)
    (density : form A w w≤3197/10000) (price : gramCost A w X≤3/50)
    (bias : Real.sqrt (avg p (fun a=>|moment w (s a)|^2))≤1/100) :
    beta A w≤237201/10000000 ∧ beta A w<3/125 := by
  have avgB := angular_budget A sy nn hw xc hp s signs law gw
  have cost : energy A w≤3197/20000 := by unfold energy R4Rounding.cost;linarith
  have mult := mul_le_mul cost bias (Real.sqrt_nonneg _) (by norm_num)
  constructor <;> linarith

end
end SparseHalfSuite.SignLaw
#print axioms SparseHalfSuite.SignLaw.pair_linear
#print axioms SparseHalfSuite.SignLaw.weights_total
#print axioms SparseHalfSuite.SignLaw.angular_budget
#print axioms SparseHalfSuite.SignLaw.additive_window
