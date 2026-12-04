import Main_ClipContraction
open Finset R3Spectral
namespace SparseHalfSuite.SignLaw
open OddRepair
noncomputable section
variable {I Ω : Type} [Fintype I] [Fintype Ω]

def avg (p v : Ω→ℝ) := ∑ a,p a*v a
def covariance (p : Ω→ℝ) (s : Ω→V I) (i j : I) := avg p (fun a=>s a i*s a j)
def pair (B X : M I) := ∑ i,∑ j,B i j*X i j
def weights (A : M I) (w : V I) : M I := fun i j=>A i j*w i*w j

theorem avg_pairs (p : Ω→ℝ) (s : Ω→V I) (B : M I) :
    avg p (fun a=>pair B (fun i j=>s a i*s a j))=pair B (covariance p s) := by
  unfold avg pair covariance
  simp only [mul_sum]
  calc
    _ = ∑ i,∑ a,∑ j,p a*(B i j*(s a i*s a j)) := sum_comm
    _ = ∑ i,∑ j,∑ a,p a*(B i j*(s a i*s a j)) := sum_congr rfl (fun _ _=>sum_comm)
    _ = _ := by
      apply sum_congr rfl;intro i _
      apply sum_congr rfl;intro j _
      simp only [avg,mul_sum]
      apply sum_congr rfl;intro a _;ring

theorem avg_square (p : Ω→ℝ) (s : Ω→V I) (w : V I) :
    avg p (fun a=>|moment w (s a)|^2)=pair (fun i j=>w i*w j) (covariance p s) := by
  rw [←avg_pairs]
  congr 1;funext a
  rw [sq_abs]
  simp only [moment,pow_two,sum_mul,mul_sum,pair]
  apply sum_congr rfl;intro i _
  apply sum_congr rfl;intro j _;ring

theorem rms (p m : Ω→ℝ) (hw : capacities p) :
    avg p m≤Real.sqrt (avg p (fun a=>(m a)^2)) := by
  let b := avg p m
  have v := sum_nonneg (s:=univ) (fun a _=>mul_nonneg (hw.1 a) (sq_nonneg (m a-b)))
  have eq a : p a*(m a-b)^2=p a*(m a)^2-2*b*(p a*m a)+b^2*p a := by ring
  simp only [eq,sum_add_distrib,sum_sub_distrib,←mul_sum,hw.2,mul_one] at v
  change 0≤avg p (fun a=>(m a)^2)-2*b*b+b^2 at v
  exact (Real.le_sqrt_of_sq_le (by change b^2≤_;linarith))

theorem gram_expansion (A : M I) (w : V I) (X : M I) :
    gramCost A w X=(form A w w+pair (weights A w) X)/2 := by
  unfold gramCost dotCost pair weights
  congr 2
  apply sum_congr rfl;intro i _
  apply sum_congr rfl;intro j _;ring

theorem sign_energy (A : M I) (w s : V I) (signs : ∀ i,s i=1 ∨ s i= -1) :
    R4Sphere.en A w s=form A w w+pair (weights A w) (fun i j=>s i*s j) := by
  have square i : (s i)^2=1 := by rcases signs i with h|h <;> simp [h]
  unfold R4Sphere.en pair weights
  simp only [square,mul_one,add_comm (form _ _ _) (∑ i,w i*row A w i)]
  change form A w w+form A (fun i=>w i*s i) (fun i=>w i*s i)=_
  congr 1
  simp only [form,row,mul_sum]
  apply sum_congr rfl;intro i _
  apply sum_congr rfl;intro j _;ring

theorem sample_budget [DecidableEq I] (A : M I) (sy : symm A) (nn : ∀ i j,0≤A i j)
    {w : V I} (hw : capacities w) (s : V I) (hs : ∀ i,s i=1 ∨ s i= -1) :
    2*beta A w≤(form A w w+pair (weights A w) (fun i j=>s i*s j))/4+
        (form A w w/2)*|moment w s| := by
  have zero : defect A w s=0 := by
    apply sum_eq_zero;intro i _;rcases hs i with h|h <;> simp [h]
  have budget := physical_repair A sy hw s (fun i=>by rcases hs i with h|h <;> rw [h] <;> norm_num)
  rw [zero,add_zero,sign_energy _ _ _ hs] at budget
  obtain ⟨f,hf,paid,_⟩ := optimum A hw
  have b0 : 0≤beta A w := by
    rw [←paid];unfold energy R4Rounding.cost form row
    exact div_nonneg (sum_nonneg (fun i _=>mul_nonneg (hf.1 i).1
      (sum_nonneg (fun j _=>mul_nonneg (nn i j) (hf.1 j).1)))) (by norm_num)
  have pay := mul_nonneg b0 (show 0≤(1+|moment w s|)^2-1 by nlinarith [abs_nonneg (moment w s),sq_nonneg |moment w s|])
  nlinarith only [budget,pay]

end
end SparseHalfSuite.SignLaw
#print axioms SparseHalfSuite.SignLaw.avg_pairs
#print axioms SparseHalfSuite.SignLaw.avg_square
#print axioms SparseHalfSuite.SignLaw.rms
#print axioms SparseHalfSuite.SignLaw.gram_expansion
#print axioms SparseHalfSuite.SignLaw.sign_energy
#print axioms SparseHalfSuite.SignLaw.sample_budget
