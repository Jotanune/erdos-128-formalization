import Main_CensusGram
open Finset R3Spectral
namespace SparseHalfSuite.CenteredCensus
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

def centeredFeasible (w : V I) : Set (M I) := {X | X∈corr ∧ ∀ i,row X w i=0}

def centeredValue (A : M I) (w : V I) : ℝ := sInf (gramCost A w '' centeredFeasible w)

theorem centered_le {A : M I} {w : V I} {X : M I} (h : X∈centeredFeasible w) :
    centeredValue A w ≤ gramCost A w X := by
  unfold centeredValue
  apply csInf_le _ (show gramCost A w X ∈ gramCost A w '' centeredFeasible w from ⟨X,h,rfl⟩)
  refine ⟨R4Sphere.sphereValue A w,?_⟩
  rintro y ⟨Y,hY,rfl⟩
  exact Census.census_value_le _ _ _ hY.1

theorem sphere_le_centered {A : M I} {w : V I} {X : M I} (h : X∈centeredFeasible w) :
    R4Sphere.sphereValue A w ≤ centeredValue A w := by
  unfold centeredValue
  apply le_csInf (show (gramCost A w '' centeredFeasible w).Nonempty from ⟨_,X,h,rfl⟩)
  rintro y ⟨Y,hY,rfl⟩
  exact Census.census_value_le _ _ _ hY.1

end
end SparseHalfSuite.CenteredCensus
#print axioms SparseHalfSuite.CenteredCensus.centered_le
#print axioms SparseHalfSuite.CenteredCensus.sphere_le_centered
