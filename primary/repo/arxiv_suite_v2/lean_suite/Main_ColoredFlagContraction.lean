import Main_ColoredTriangularBlocks
open Finset R3Spectral
namespace SparseHalfSuite.ColoredCuts
open Cuts PentagonGluing
noncomputable section
variable {J K Ω : Type} [Fintype J] [LinearOrder J] [Fintype K] [Fintype Ω]

def flagCoefficient (L : J→K→ℤ) (scale : ℤ) (flag : Option J) (s : K):ℝ:=
  match flag with | none=>0 | some i=>(L i s:ℝ)/(scale:ℝ)
def flagIndicator (a b : Option J) (i j : J):ℝ:=if a=some i ∧ b=some j then 1 else 0

theorem flag_contraction (L : J→K→ℤ) (S : ℤ) (a b : Option J) :
    (∑ s,flagCoefficient L S a s*flagCoefficient L S b s)=
      ∑ i,∑ j,flagIndicator a b i j*(∑ s,((L i s:ℝ)/S)*((L j s:ℝ)/S)):=by
  cases a with
  | none=>simp [flagCoefficient,flagIndicator]
  | some i=>
    cases b with
    | none=>simp [flagCoefficient,flagIndicator]
    | some j=>
      simp only [flagCoefficient]
      classical
      have entry a b:flagIndicator (some i) (some j) a b*(∑ s,((L a s:ℝ)/S)*((L b s:ℝ)/S))=
          if a=i then (if b=j then ∑ s,((L i s:ℝ)/S)*((L j s:ℝ)/S) else 0) else 0:=by
        by_cases aa:a=i <;> by_cases bb:b=j <;> simp_all [flagIndicator,eq_comm]
      rw [sum_congr rfl (fun a _=>sum_congr rfl (fun b _=>entry a b))]
      simp

/-- An orbit table counts ordered pairs of nonempty flags, including its
integer divisor. Symmetry of the counts determines the off-diagonal factor. -/
theorem orbit_gram_price (L : J→K→ℤ) (m : J→J→ℤ) (sym : ∀ i j,m i j=m j i)
    (divisor scale : ℤ) (π : V Ω) (a b : Ω→Option J)
    (entries : ∀ i j,(m i j:ℝ)/divisor=average π (fun ω=>flagIndicator (a ω) (b ω) i j)) :
    (∑ i,∑ j,upperEntry i j ((integerGram L i j:ℝ)*(m i j:ℝ)))/((divisor:ℝ)*scale^2)=
    average π (fun ω=>∑ s,flagCoefficient L scale (a ω) s*flagCoefficient L scale (b ω) s) := by
  rw [packed_block_price L m sym]
  simp_rw [flag_contraction,avg_sum,entries]
  apply sum_congr rfl;intro i _
  apply sum_congr rfl;intro j _
  let M:=(∑ s,((L i s:ℝ)/scale)*((L j s:ℝ)/scale))
  change average π (fun ω=>flagIndicator (a ω) (b ω) i j)*M=
    average π (fun ω=>flagIndicator (a ω) (b ω) i j*M)
  simp_rw [mul_comm _ M,avg_scale]
end
end SparseHalfSuite.ColoredCuts
#print axioms SparseHalfSuite.ColoredCuts.flag_contraction
#print axioms SparseHalfSuite.ColoredCuts.orbit_gram_price
