import Rigidity_KernelBooks

open MeasureTheory Set Filter
namespace SparseHalfSuite.Graphon
noncomputable section
variable {X : Type} [MeasurableSpace X]

def bookCoef (c D : ℝ) : Fin 5→ℝ := ![c^2*D^2,-2*c*D*(c+D),c^2+4*c*D+D^2,-2*(c+D),1]

theorem book_polynomial (a k c D : ℝ) :
    (1-a)*(k-c)^2*(k-D)^2 = ∑ n : Fin 5, bookCoef c D n*((1-a)*k^(n:ℕ)) := by
  simp [Fin.sum_univ_succ,bookCoef];ring

theorem codegree_defect_books (μ : Measure X) [IsProbabilityMeasure μ] {W : X×X→ℝ}
    (hm : Measurable W) (hw : ∀ p,W p∈Icc 0 1) (c D : ℝ) :
    (∫ p,codegreeError μ W c D p ∂(μ.prod μ)) =
      ∑ n : Fin 5,bookCoef c D n*(bookDensity μ W false n-bookDensity μ W true n) := by
  let ν := μ.prod μ
  let k := commonDegree μ W
  have powInt (n : ℕ) : Integrable (fun p=>k p^n) ν := bounded_integrable ν
    ((common_measurable μ hm).pow_const n) (fun p=>
    ⟨pow_nonneg (common_range μ hm hw p).1 _,pow_le_one₀ (common_range μ hm hw p).1 (common_range μ hm hw p).2⟩)
  have joined (n : ℕ) : Integrable (fun p=>W p*k p^n) ν := bounded_integrable ν
    (hm.mul ((common_measurable μ hm).pow_const n)) (fun p=> by
      have kr := common_range μ hm hw p
      have k0 := pow_nonneg kr.1 n
      exact ⟨mul_nonneg (hw p).1 k0,(mul_le_of_le_one_left k0 (hw p).2).trans (pow_le_one₀ kr.1 kr.2)⟩)
  let f (n : Fin 5) (p : X×X) := k p^(n:ℕ)-W p*k p^(n:ℕ)
  have fi (n : Fin 5) : Integrable (f n) ν := (powInt n).sub (joined n)
  have each (n : Fin 5) : (∫ p, f n p ∂ν)=bookDensity μ W false n-bookDensity μ W true n := by
    change (∫ p, k p^(n:ℕ)-W p*k p^(n:ℕ) ∂ν)=_
    rw [integral_sub (powInt n) (joined n)]
    simp [bookDensity,book_power,k,ν]
  have terms (p : X×X) : codegreeError μ W c D p = ∑ n : Fin 5,bookCoef c D n*f n p := by
    rw [codegreeError,book_polynomial]
    apply Finset.sum_congr rfl;intro n _;dsimp [f,k];ring
  simp_rw [terms]
  rw [integral_finset_sum _ (fun n _=>show Integrable (fun p=>bookCoef c D n*f n p) ν from (fi n).const_mul _)]
  simp_rw [integral_const_mul,each]

end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.book_polynomial
#print axioms SparseHalfSuite.Graphon.codegree_defect_books
