import RootedIID
import HCPhys
import Floor2390

open Finset R3Spectral
open HybridFiniteLift SparseHalfSuite SparseHalfSuite.Cuts SparseHalfSuite.Minimum SparseHalfSuite.PathStructure SparseHalfSuite.DegreeReduction

namespace HybridCutSquare
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def hcPrice (A : M ι) (w : V ι) (pick : ι → Bool) (ell b cap : ℝ) : ℝ :=
  (form A w w + form A (HybridHC.signedPart pick w) (HybridHC.signedPart pick w))/4
   + ((cap/2-4*b)*ell/2-2*b)
   + ((cap/2-4*b)/(2*ell)-2*b)*(∑ i, HybridHC.signedPart pick w i)^2

theorem marked_hc_square (A : M ι) (sy : symm A) (w : V ι) (hw : capacities w)
    (pick : (Fin 4 → ι) → ι → Bool) (mark : (Fin 4 → ι) → Bool)
    (flag : (Fin 4 → ι) → (Fin 1 → ι) → ℝ)
    (ell b cap : ℝ) (ell_pos : 0<ell) (bad : b≤beta A w)
    (density : energy A w≤cap/2) (risk : 0≤cap/2-4*b) :
    0 ≤ expectation (Fin 4 ⊕ (Fin 1 ⊕ Fin 1)) w
      (rootedProduct (fun r => if mark r then hcPrice A w (pick r) ell b cap else 0) flag) := by
  apply rooted_gram_nonneg w hw.1 _ _ flag
  intro r
  split
  · exact HybridHC.signedCut A sy w hw (pick r) ell b cap ell_pos bad density risk
  · exact le_rfl

theorem marked_cut_square (E : ι → ι → Prop) [DecidableRel E]
    (sy : Symmetric E) (ir : Irreflexive E) (tf : TriangleFree E)
    (w : V ι) (hw : capacities w) (bad : (239/10000 : ℝ)≤beta (matrixOf E) w)
    (color : (Fin 4 → ι) → Finset ι) (mark : (Fin 4 → ι) → Bool)
    (flag : (Fin 4 → ι) → (Fin 1 → ι) → ℝ) :
    0 ≤ expectation (Fin 4 ⊕ (Fin 1 ⊕ Fin 1)) w
      (rootedProduct (fun r => if mark r then
        Cuts.insideCost (matrixOf E) w (color r) - 198749/5000000 else 0) flag) := by
  apply rooted_gram_nonneg w hw.1 _ _ flag
  intro r
  split
  · exact sub_nonneg.mpr (Cuts.cut_floor_2390 E sy ir tf hw bad (color r)).le
  · exact le_rfl
end
end HybridCutSquare
#print axioms HybridCutSquare.marked_hc_square
#print axioms HybridCutSquare.marked_cut_square
