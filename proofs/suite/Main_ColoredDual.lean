import Main_ColoredSample
open Finset R3Spectral
namespace SparseHalfSuite.ColoredCuts
open Cuts PentagonGluing
noncomputable section

/-- Two extensions are drawn independently after fixing the same ordered roots. -/
theorem conditional_square {R U B : Type} [Fintype R] [Fintype U] [Fintype B]
    (π : V R) (ν : V U) (law : capacities π) (F : R→U→B→ℝ) :
    0≤average π (fun r=>average (productLaw ν ν)
      (fun p=>∑ j,F r p.1 j*F r p.2 j)) := by
  have square (r : R) (j : B) : average (productLaw ν ν) (fun p=>F r p.1 j*F r p.2 j)=
      (average ν (fun u=>F r u j))^2 := by
    let m := average ν (fun u=>F r u j)
    rw [product_average,pow_two]
    have inner a : average ν (fun b=>F r a j*F r b j)=m*F r a j :=
      (avg_scale ν _ _).trans (mul_comm _ _)
    change average ν (fun a=>average ν (fun b=>F r a j*F r b j))=m*m
    simp_rw [inner];exact avg_scale ν _ m
  have atRoot r : 0≤average (productLaw ν ν) (fun p=>∑ j,F r p.1 j*F r p.2 j) := by
    rw [avg_sum];simp_rw [square];exact sum_nonneg fun j _=>sq_nonneg _
  exact sum_nonneg (fun r _=>mul_nonneg (law.1 r) (atRoot r))

/-- The diagonal pivots may be zero. A factorization is used as an identity on each pair of flags. -/
theorem rational_block {R U B : Type} [Fintype R] [Fintype U] [Fintype B]
    {J : Type} (π : V R) (ν : V U) (law : capacities π)
    (flag : R→U→J) (factor : J→B→ℚ) (scale : ℚ) (score : J→J→ℝ)
    (table : ∀ a b,score a b=∑ k,((factor a k:ℝ)/scale)*((factor b k:ℝ)/scale)) :
    0≤average π (fun r=>average (productLaw ν ν) (fun p=>score (flag r p.1) (flag r p.2))) := by
  simp_rw [table]
  exact conditional_square π ν law (fun r u k=>(factor (flag r u) k:ℝ)/scale)

theorem dual_fibre_test {Ω K C D J B : Type} [Fintype Ω] [Fintype J] [Fintype B]
    (π : V Ω) (law : capacities π) (key : Ω→K) (first : Ω→C) (second : Ω→D)
    (rows : J→K→ℝ) (mult : J→ℝ) (blocks : B→K→ℝ)
    (fine₁ : C→ℝ) (fine₂ : D→ℝ) (top₁ top₂ : K→ℝ)
    (coef : ∀ j,0≤mult j)
    (rowMean : ∀ j,0≤average π (fun o=>rows j (key o)))
    (blockMean : ∀ b,0≤average π (fun o=>blocks b (key o)))
    (refinedMean : 0≤average π (fun o=>fine₁ (first o)+fine₂ (second o)))
    (bound₁ : ∀ o,fine₁ (first o)≤top₁ (key o)) (bound₂ : ∀ o,fine₂ (second o)≤top₂ (key o))
    {ceiling : ℝ} (strict : ceiling<0)
    (numerical : ∀ k,(∑ j,mult j*rows j k)+(∑ b,blocks b k)+top₁ k+top₂ k≤ceiling) : False := by
  let f o := (∑ j,mult j*rows j (key o))+(∑ b,blocks b (key o))+(fine₁ (first o)+fine₂ (second o))
  have cap := average_cap π law f ceiling (fun o _=>by
    dsimp [f];linarith only [numerical (key o),bound₁ o,bound₂ o])
  have weighted : (∑ j,mult j*average π (fun o=>rows j (key o)))=
      average π (fun o=>∑ j,mult j*rows j (key o)) := by rw [avg_sum];simp_rw [avg_scale]
  have combined : average π f=(∑ j,mult j*average π (fun o=>rows j (key o)))+
      (∑ b,average π (fun o=>blocks b (key o)))+average π (fun o=>fine₁ (first o)+fine₂ (second o)) := by
    change average π ((fun o=>∑ j,mult j*rows j (key o))+(fun o=>∑ b,blocks b (key o))+
      (fun o=>fine₁ (first o)+fine₂ (second o)))=_
    rw [map_add,map_add,←weighted,avg_sum]
  have positive : 0≤average π f := by
    rw [combined];exact add_nonneg (add_nonneg (sum_nonneg fun j _=>mul_nonneg (coef j) (rowMean j))
      (sum_nonneg fun j _=>blockMean j)) refinedMean
  exact strict.not_ge (positive.trans cap)
end
end SparseHalfSuite.ColoredCuts
#print axioms SparseHalfSuite.ColoredCuts.conditional_square
#print axioms SparseHalfSuite.ColoredCuts.rational_block
#print axioms SparseHalfSuite.ColoredCuts.dual_fibre_test
