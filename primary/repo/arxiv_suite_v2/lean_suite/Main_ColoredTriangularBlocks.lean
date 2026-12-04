import Main_ColoredSquareFlags
import Main_ColoredUpwardRounding
open Finset
namespace SparseHalfSuite.ColoredCuts
noncomputable section
variable {J K : Type} [Fintype J] [LinearOrder J] [Fintype K]

def upperEntry (i j : J) (v : ℝ):ℝ:=if i=j then v else if i<j then 2*v else 0

theorem upper_triangle (F : J→J→ℝ) (symmetric : ∀ i j,F i j=F j i) :
    (∑ i,∑ j,upperEntry i j (F i j))=∑ i,∑ j,F i j:=by
  let a i j:=if i<j then F i j else 0
  let b i j:=if i=j then F i j else 0
  have full i j : F i j=a i j+a j i+b i j:=by
    rcases lt_trichotomy i j with lo|eq|hi
    · simp [a,b,lo,lo.ne,lo.asymm]
    · subst j;simp [a,b]
    · simp [a,b,hi,hi.asymm,hi.ne'];exact symmetric _ _
  have half i j : upperEntry i j (F i j)=2*a i j+b i j:=by
    by_cases eq:i=j
    · subst j;simp [upperEntry,a,b]
    · by_cases less:i<j <;> simp [upperEntry,a,b,eq,less]
  have transposed : (∑ i,∑ j,a j i)=∑ i,∑ j,a i j:=sum_comm
  conv_rhs => enter [2,i,2,j];rw [full i j]
  simp only [half,sum_add_distrib,←mul_sum,transposed];ring

def integerGram (L : J→K→ℤ) (i j : J):ℤ:=∑ k,L i k*L j k

omit [Fintype J] [LinearOrder J] in
theorem integer_gram_symm (L : J→K→ℤ) (i j : J):integerGram L i j=integerGram L j i:=by
  unfold integerGram;apply sum_congr rfl;intro k _;ring

theorem packed_block_price (L : J→K→ℤ) (m : J→J→ℤ) (sym : ∀ i j,m i j=m j i)
    (divisor scale : ℤ) :
    (∑ i,∑ j,upperEntry i j ((integerGram L i j:ℝ)*(m i j:ℝ)))/((divisor:ℝ)*scale^2)=
    ∑ i,∑ j,((m i j:ℝ)/divisor)*(∑ k,((L i k:ℝ)/scale)*((L j k:ℝ)/scale)) := by
  rw [upper_triangle (fun i j=>(integerGram L i j:ℝ)*(m i j:ℝ)) (by
    intro i j;change (integerGram L i j:ℝ)*(m i j:ℝ)=(integerGram L j i:ℝ)*(m j i:ℝ)
    rw [integer_gram_symm L i j,sym i j])]
  simp only [div_eq_mul_inv,sum_mul]
  apply sum_congr rfl;intro i _
  apply sum_congr rfl;intro j _
  unfold integerGram
  push_cast
  simp only [sum_mul,mul_sum]
  apply sum_congr rfl;intro k _
  simp only [mul_inv_rev,inv_pow];ring
end
end SparseHalfSuite.ColoredCuts
#print axioms SparseHalfSuite.ColoredCuts.upper_triangle
#print axioms SparseHalfSuite.ColoredCuts.integer_gram_symm
#print axioms SparseHalfSuite.ColoredCuts.packed_block_price
