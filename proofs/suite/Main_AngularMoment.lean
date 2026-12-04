import Main_Hyperplane
open Finset R3Spectral
namespace SparseHalfSuite.SignLaw
open OddRepair
noncomputable section
variable {I Ω : Type} [Fintype I] [DecidableEq I] [Fintype Ω]

omit [DecidableEq I] in
theorem angular_variance {p : Ω→ℝ} {s : Ω→V I} {X : M I} (w : V I) (law : Angular p s X) :
    avg p (fun a=>|moment w (s a)|^2)=(2/Real.pi)*(∑ i,∑ j,w i*w j*Real.arcsin (X i j)) := by
  rw [avg_square]
  simp only [pair,mul_sum]
  apply sum_congr rfl;intro i _
  apply sum_congr rfl;intro j _;rw [law i j];ring

theorem cubic_window (A : M I) (sy : symm A) (nn : ∀ i j,0≤A i j)
    {w : V I} (hw : capacities w) {X : M I} (xc : X∈corr) {p : Ω→ℝ} (hp : capacities p)
    (s : Ω→V I) (signs : ∀ a i,s a i=1 ∨ s a i= -1) (law : Angular p s X) (gw : GWRatio)
    (center : ∀ i,row X w i=0)
    (density : form A w w≤3197/10000) (price : gramCost A w X≤1/40)
    (cubic : (∑ i,∑ j,w i*w j*|X i j|^3)≤1/50) :
    beta A w≤464617/20000000 ∧ beta A w<3/125 := by
  have P0 : 0≤energy A w := by
    unfold energy R4Rounding.cost form row
    exact div_nonneg (sum_nonneg (fun i _=>mul_nonneg (hw.1 i)
      (sum_nonneg (fun j _=>mul_nonneg (nn i j) (hw.1 j))))) (by norm_num)
  have centerSum : (∑ i,∑ j,w i*w j*X i j)=0 := by
    have eq (i : I) : (∑ j,w i*w j*X i j)=w i*row X w i := by
      simp only [row,mul_sum];apply sum_congr rfl;intro j _;ring
    simp [eq,center]
  have centered := R3Arcsine.centered_moment w X hw.1 (corr_entry xc) centerSum
  rw [←angular_variance w law] at centered
  have pos : 0≤avg p (fun a=>|moment w (s a)|^2) :=
    sum_nonneg (fun a _=>mul_nonneg (hp.1 a) (sq_nonneg _))
  have vv := (Real.sq_sqrt pos).le.trans centered
  exact R3Arcsine.momentRegime _ _ _ _ _ P0
    (by change form A w w/2≤_;linarith) price
    (sum_nonneg (fun i _=>sum_nonneg (fun j _=>mul_nonneg (mul_nonneg (hw.1 i) (hw.1 j)) (pow_nonneg (abs_nonneg _) _))))
    cubic vv (angular_budget A sy nn hw xc hp s signs law gw)
end
end SparseHalfSuite.SignLaw
#print axioms SparseHalfSuite.SignLaw.angular_variance
#print axioms SparseHalfSuite.SignLaw.cubic_window
