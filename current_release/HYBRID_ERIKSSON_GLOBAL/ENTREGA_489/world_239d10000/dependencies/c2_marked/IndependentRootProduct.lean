import RootedIID
import ParametricSignature

open Finset R3Spectral HybridFiniteLift SparseHalfSuite SparseHalfSuite.Completion
open SparseHalfSuite.Cuts SparseHalfSuite.Minimum SparseHalfSuite.PathStructure SparseHalfSuite.DegreeReduction
namespace HybridIndependentProducts
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {E : ι → ι → Prop} [DecidableRel E]

def factor (useCap : Bool) (cap mass : ℝ) : ℝ := if useCap then cap-mass else mass

omit [DecidableEq ι] in
theorem mass_factor (cap : ℝ) (w : V ι) (hw : capacities w) (S : Finset ι)
    (bound : value w S ≤ cap) (kind : Bool) : 0 ≤ factor kind cap (value w S) := by
  cases kind
  · exact sum_nonneg (fun i _ => hw.1 i)
  · exact sub_nonneg.mpr bound

theorem pair_square (sy : Symmetric E) (ir : Irreflexive E) (tf : TriangleFree E)
    (w : V ι) (hw : capacities w) {cap b : ℝ} (bad : b ≤ beta (matrixOf E) w)
    (left : 1/3 ≤ cap) (right : cap ≤ 3/8) (small : lowerEnvelope cap < b) (large : 3/128 < b)
    (S T : (Fin 4 → ι) → Finset ι) (indS : ∀ r, Independent E (S r)) (indT : ∀ r, Independent E (T r))
    (kind₁ kind₂ : Bool) (mark : (Fin 4 → ι) → Bool) (flag : (Fin 4 → ι) → (Fin 1 → ι) → ℝ) :
    0 ≤ expectation (Fin 4 ⊕ (Fin 1 ⊕ Fin 1)) w (rootedProduct (fun r => if mark r then
      factor kind₁ cap (value w (S r)) * factor kind₂ cap (value w (T r)) else 0) flag) := by
  apply rooted_gram_nonneg w hw.1 _ _ flag
  intro r
  split
  · apply mul_nonneg
    · exact mass_factor cap w hw (S r) (independent_cap_parametric sy ir tf hw bad left right small large _ (indS r)).le kind₁
    · exact mass_factor cap w hw (T r) (independent_cap_parametric sy ir tf hw bad left right small large _ (indT r)).le kind₂
  · exact le_rfl
end
end HybridIndependentProducts
#print axioms HybridIndependentProducts.pair_square
