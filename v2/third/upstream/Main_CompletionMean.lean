import Main_CompletionDraw
open Finset R3Spectral
namespace SparseHalfSuite.Completion
open Cuts
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

def drawCost (b h r : ℝ) := b*(h-r)/2+r*(h-r)+(h-r)^2/4

theorem tangent (b d h r : ℝ) :
    drawCost b h r≤drawCost b h (d/2)+(h/2-b/2-3*d/4)*(r-d/2) := by
  unfold drawCost;nlinarith only [sq_nonneg (r-d/2)]

theorem exchange_moments (M : M I) (sym : symm M) (U D : V I) :
    (∑ i,U i*row M D i)=∑ j,D j*row M U j ∧
    (∑ i,U i*form M (neighborMass M D i) U)=∑ j,D j*(row M U j)^2 := by
  constructor
  · exact form_symm sym U D
  · unfold form; simp_rw [mul_sum];rw [sum_comm]
    apply sum_congr rfl;intro j _
    calc
      _ = ∑ i,(D j*row M U j)*(M j i*U i) := by
        apply sum_congr rfl;intro i _;unfold neighborMass;rw [sym i j];ring
      _ = _ := by rw [←mul_sum];change _*(row M U j)=_;ring

theorem mean_draw {M : M I} (sym : symm M) (U D : V I) (u0 : ∀ i,0≤U i) (d0 : ∀ i,0≤D i)
    {b d h k c bill : ℝ} (bp : 0<b) (mass : (∑ i,U i)=b) (exterior : (∑ i,D i)=d)
    (slope : 0≤k+h/2-3*d/4) (prices : ∀ i,0<D i → k≤row M U i ∧ row M U i≤b/2)
    (draw : ∀ i,0<U i → c≤bill+form M (neighborMass M D i) U+drawCost b h (row M D i)) :
    c≤bill+b*d/4+drawCost b h (d/2) := by
  let s := row M U
  let r := row M D
  let N := neighborMass M D
  let l := h/2-b/2-3*d/4
  let base := bill+drawCost b h (d/2)-l*(d/2)
  have point (i : I) : U i*c ≤ U i*base+U i*form M (N i) U+(U i*r i)*l := by
    rcases (u0 i).eq_or_lt with z|positive
    · simp [←z]
    · have tan := tangent b d h (r i)
      have loc := draw i positive
      have bound : c≤base+form M (N i) U+r i*l := by dsimp [base,l];linarith only [tan,loc]
      nlinarith only [mul_le_mul_of_nonneg_left bound (u0 i)]
  have total := sum_le_sum (s:=univ) (fun i _=>point i)
  have swap := exchange_moments M sym U D
  simp only [sum_add_distrib,←sum_mul,mass] at total
  let m := ∑ i,D i*s i
  have swap1 : (∑ i,U i*r i)=m := swap.1
  have swap2 : (∑ i,U i*form M (N i) U)=∑ i,D i*(s i)^2 := swap.2
  rw [swap1,swap2] at total
  have sec (i : I) : D i*(s i)^2≤(D i*s i)*(k+b/2)-D i*(k*b/2) := by
    rcases (d0 i).eq_or_lt with z|pos
    · simp [←z]
    · obtain ⟨low,high⟩ := prices i pos
      have prod := mul_nonneg (sub_nonneg.mpr low) (sub_nonneg.mpr high)
      change 0≤(s i-k)*(b/2-s i) at prod
      nlinarith only [mul_nonneg (d0 i) prod]
  have upper (i : I) : D i*s i≤D i*(b/2) := by
    rcases (d0 i).eq_or_lt with z|pos
    · simp [←z]
    · exact mul_le_mul_of_nonneg_left (prices i pos).2 pos.le
  have cap := sum_le_sum (s:=univ) (fun i _=>upper i)
  have secant := sum_le_sum (s:=univ) (fun i _=>sec i)
  rw [←sum_mul,exterior] at cap
  change m≤d*(b/2) at cap
  simp only [sum_sub_distrib,←sum_mul,exterior] at secant
  change _≤m*(k+b/2)-d*(k*b/2) at secant
  have coeff : 0≤k+b/2+l := by dsimp [l];linarith only [slope]
  have extra := mul_le_mul_of_nonneg_right cap coeff
  apply le_of_mul_le_mul_left (a:=b) _ bp
  dsimp only [base,l] at total extra
  nlinarith only [total,secant,extra]
end
end SparseHalfSuite.Completion
#print axioms SparseHalfSuite.Completion.tangent
#print axioms SparseHalfSuite.Completion.exchange_moments
#print axioms SparseHalfSuite.Completion.mean_draw

