import Main_DensityFusionCutDilution
import Main_DensityPurchasesWindow

open Finset R3Spectral
namespace SparseHalfSuite.DensityWindow
open Cuts
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

/-- Every finite triangle-free graph of edge density at most 13/50 has a
physical half strictly below 23/1000. The external cut theorem is unweighted. -/
theorem density_thirteen_fiftieths (A : M I) (tf : R4Sphere.TF A) {w : V I} (hw : capacities w)
    (low : DensityCut (Set.Iio (2486/10000)) (1/25)) (density : 2*energy A w≤13/50) :
    beta A w<23/1000 := by
  by_cases boundary : energy A w≤1243/10000
  · exact low_density_half A tf hw low boundary
  obtain ⟨S,cheap⟩:=diluted_cut A tf hw low (le_of_not_ge boundary)
  apply screen_from_cut A tf hw S true _ cheap
  exact ⟨le_of_not_ge boundary,by linarith only [density]⟩

/-- A cut of the specified cost on the input graph extends the density
window to 7/25, independently of any external bound on cuts. -/
theorem density_seven_twenty_fifths (A : M I) (tf : R4Sphere.TF A) {w : V I} (hw : capacities w)
    (density : 2*energy A w≤7/25) (cut : ∃ S : Finset I,insideCost A w S≤1/25) :
    beta A w<23/1000 := by
  obtain ⟨S,cheap⟩:=cut
  by_cases low : energy A w≤1243/10000
  · exact low_density_from_shore A tf hw S cheap low
  by_cases mid : energy A w≤13/100
  · apply screen_from_cut A tf hw S true ⟨le_of_not_ge low,mid⟩
    change insideCost A w S≤400*energy A w/1243
    linarith only [cheap,lt_of_not_ge low]
  · apply screen_from_cut A tf hw S false _ cheap
    exact ⟨le_of_not_ge mid,by linarith only [density]⟩
end
end SparseHalfSuite.DensityWindow
#print axioms SparseHalfSuite.DensityWindow.density_thirteen_fiftieths
#print axioms SparseHalfSuite.DensityWindow.density_seven_twenty_fifths
