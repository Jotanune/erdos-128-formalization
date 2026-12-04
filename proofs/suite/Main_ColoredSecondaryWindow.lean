import Main_ColoredStoredBudgets
import Main_ColoredSecondaryCuts
import Main_InducedDensityCut
open Finset R3Spectral
namespace SparseHalfSuite.ColoredCuts
open Cuts Minimum PathStructure DegreeReduction

def archiveCutPrice (n:Fin 17):CutPrices:=
  archiveScalarPrices[n.val]'(by rw [archived_scalar_prices.1];exact n.isLt)
def archiveWedgeBudget (n:Fin 17):Wedge.Budget:=
  storedBudgets[n.val]'(by rw [budgets_check.1,archived_scalar_prices.1];exact n.isLt)

theorem low_shore_certificates : ∀ n:Fin 17,
    (archiveCutPrice n).check=true ∧ (archiveWedgeBudget n).check (archiveCutPrice n)=true ∧
    (archiveWedgeBudget n).mh<1243/10000:=by decide +kernel

theorem physical_low_shore (n:Fin 17) {x z i L:ℝ}
    (dom:PriceDomain (archiveCutPrice n).region x z i L):
    2*shoreJ coloredThreshold x z/(1-x)^2<2486/10000:=by
  obtain ⟨ok,pass,low⟩:=low_shore_certificates n
  have fit:=(archiveWedgeBudget n).physical (archiveCutPrice n) ok pass dom
  have bound:=fit.2.2.2.2.2.2.1
  have h := (Rat.cast_lt (K:=ℝ)).mpr low
  norm_num only [Rat.cast_div,Rat.cast_ofNat] at h
  change shoreJ coloredThreshold x z/(1-x)^2 ≤ _ at bound
  calc
    _ = 2*(shoreJ coloredThreshold x z/(1-x)^2) := by ring
    _ < 2*(1243/10000) := by linarith only [bound,h]
    _ = _ := by norm_num

theorem boxed_secondary_cut {I:Type} [Fintype I] [DecidableEq I] (A:M I) (tf:R4Sphere.TF A) (w:V I)
    (hw:capacities w) (Y:Finset I) (yp:0<value w Y) (n:Fin 17) {x z i L:ℝ}
    (dom:PriceDomain (archiveCutPrice n).region x z i L) (mass:value w Y=1-x)
    (internal:energy A (shore w Y)=shoreJ coloredThreshold x z)
    (bcl:DensityCut (Set.Iio (2486/10000)) (1/25)):
    ∃ U V:Finset I,U∪V=Y ∧ Disjoint U V ∧ value w U≤value w V ∧
      energy A (shore w U)+energy A (shore w V)≤(value w Y)^2/25 ∧
      energy A (shore w U)+energy A (shore w V)≤(2/47)*(value w Y)^2 ∧
      ∀ R,energy A (shore w U)+energy A (shore w V)≤energy A (shore w (Y∩R))+energy A (shore w (Y∩Rᶜ)):=by
  have low:2*energy A (shore w Y)/(value w Y)^2<2486/10000:=by rw [mass,internal];exact physical_low_shore n dom
  obtain ⟨U,V,un,dis,small,cost,minimum⟩:=secondary_minimum_cut A tf hw Y yp low bcl
  refine ⟨U,V,un,dis,small,cost,cost.trans ?_,minimum⟩
  nlinarith only [sq_nonneg (value w Y)]
end SparseHalfSuite.ColoredCuts
#print axioms SparseHalfSuite.ColoredCuts.low_shore_certificates
#print axioms SparseHalfSuite.ColoredCuts.physical_low_shore
#print axioms SparseHalfSuite.ColoredCuts.boxed_secondary_cut
