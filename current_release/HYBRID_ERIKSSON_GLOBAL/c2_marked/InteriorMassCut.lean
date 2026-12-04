import IndependentRootProduct
import FractionalRootedSquare

open Finset R3Spectral HybridFiniteLift SparseHalfSuite SparseHalfSuite.Completion
open SparseHalfSuite.Cuts SparseHalfSuite.Minimum SparseHalfSuite.PathStructure SparseHalfSuite.DegreeReduction
open HybridIndependentProducts
namespace HybridCutMass
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {E : ι → ι → Prop} [DecidableRel E]

theorem cut_weighted (sy : Symmetric E) (ir : Irreflexive E) (tf : TriangleFree E)
    (w : V ι) (hw : capacities w) {cap b : ℝ} (bad : b ≤ beta (matrixOf E) w)
    (left : 1/3 ≤ cap) (right : cap ≤ 3/8) (small : lowerEnvelope cap < b) (large : 3/128 < b)
    (S T : Finset ι) (hs : Independent E S) (ht : Independent E T) (k l : Bool)
    (c : ℝ) (hc : 0 ≤ c) :
    0 ≤ c * factor k cap (value w S) * factor l cap (value w T) := by
  apply mul_nonneg
  · exact mul_nonneg hc (mass_factor cap w hw S
      (independent_cap_parametric sy ir tf hw bad left right small large S hs).le k)
  · exact mass_factor cap w hw T
      (independent_cap_parametric sy ir tf hw bad left right small large T ht).le l

theorem mincut_budget (A : M ι) (w : V ι) (I : ℝ)
    (h : ∀ S, I ≤ insideCost A w S) (S : Finset ι) : 0 ≤ insideCost A w S - I :=
  sub_nonneg.mpr (h S)

theorem purchase_budget (A : M ι) (sy : symm A) (w : V ι) (hw : capacities w)
    (pick : ι → Bool) (ell b cap : ℝ) (ep : 0 < ell) (bad : b ≤ beta A w)
    (density : energy A w ≤ cap/2) (risk : 0 ≤ cap/2-4*b) :
    0 ≤ HybridCutSquare.hcPrice A w pick ell b cap :=
  HybridHC.signedCut A sy w hw pick ell b cap ep bad density risk
end
end HybridCutMass
#print axioms HybridCutMass.cut_weighted
#print axioms HybridCutMass.mincut_budget
#print axioms HybridCutMass.purchase_budget
