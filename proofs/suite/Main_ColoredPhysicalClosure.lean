import Main_ColoredPhysicalBridge
import Main_ColoredLeafAllocation
import Main_ColoredWedgeSource
import Main_ColoredAllOrdinaryPrices
import Main_ColoredAllMarkedPrices
open Finset R3Spectral
namespace SparseHalfSuite.ColoredCuts.FlagEncoder
open Cuts MaskCode IntegerLedger Minimum PentagonGluing DegreeReduction CubicLaw PathStructure

variable {I:Type} [Fintype I] [DecidableEq I] {E:I→I→Prop} [DecidableRel E]
variable {S:Finset I} {w:V I} {x z L:ℝ}

theorem excludes_original (i:Fin 17):¬CutInstance i E S w x z L:=
  excludes_checked all_ordinary_prices all_marked_prices i

/-- The selected quota branch exists also at equality, where either certificate suffices. -/
theorem excludes_allocated (g:Fin 15) (leaf:WindowBox) (member:leaf∈allocatedCells g)
    (point:inWindow (coord4 x z (insideCost (matrixOf E) w S) L) leaf):¬FrontierPoint E S w x z L:=by
  intro h
  obtain ⟨i,hit⟩:=allocate_original h g leaf member point
  exact excludes_original i hit

theorem excludes_regional_leaf (g:Fin 15) (leaf:WindowBox) (member:leaf∈allocatedCells g)
    (point:inWindow (coord4 x z (insideCost (matrixOf E) w S) L) leaf):¬RegionalPoint E S w x z L:=
  fun h=>excludes_allocated g leaf member point h.prices

theorem beta_below_original_leaf (g:Fin 15) (leaf:WindowBox) (member:leaf∈allocatedCells g)
    (point:inWindow (coord4 x z (insideCost (matrixOf E) w S) L) leaf)
    (sym:Symmetric E) (irr:Irreflexive E) (tf:TriangleFree E) (hw:capacities w) (positive:∀ v,0<w v)
    (maximum:∀ v,capacities v→beta (matrixOf E) v≤beta (matrixOf E) w) (minS:TraceCut.orientedMinimum E w S)
    (bip:R4Rounding.LargeCut (2/47)) (low:DensityCut (Set.Iio (2486/10000)) (1/25))
    (high:DensityCut (Set.Ioi (3197/10000)) (1/25)) (bi:DiscreteParts 2 (1/16)) (tri:DiscreteParts 3 (1/36))
    (earlier:EarlierCutBounds E w) (mass:value w S=x)
    (right:energy (matrixOf E) (shore w Sᶜ)=shoreJ coloredThreshold x z)
    (cost:form (matrixOf E) (shore w S) (shore w Sᶜ)=x*(1-x)*L):beta (matrixOf E) w<489/20000:=by
  by_contra! bad
  exact excludes_regional_leaf g leaf member point
    ⟨sym,irr,tf,hw,positive,maximum,minS,earlier.wedge sym irr tf hw bip low high bad,bad,bi,tri,low,mass,right,cost⟩

theorem excludes_74_large:¬CutInstance (0:Fin 17) E S w x z L:=excludes_original _
theorem excludes_74_small:¬CutInstance (1:Fin 17) E S w x z L:=excludes_original _
theorem excludes_75_large:¬CutInstance (2:Fin 17) E S w x z L:=excludes_original _
theorem excludes_75_small:¬CutInstance (3:Fin 17) E S w x z L:=excludes_original _
theorem excludes_patch_14_any:¬CutInstance (4:Fin 17) E S w x z L:=excludes_original _
theorem excludes_patch_71_any:¬CutInstance (5:Fin 17) E S w x z L:=excludes_original _
theorem excludes_tile_44_10_any:¬CutInstance (6:Fin 17) E S w x z L:=excludes_original _
theorem excludes_tile_44_11_any:¬CutInstance (7:Fin 17) E S w x z L:=excludes_original _
theorem excludes_tile_44_13_any:¬CutInstance (8:Fin 17) E S w x z L:=excludes_original _
theorem excludes_tile_44_35_any:¬CutInstance (9:Fin 17) E S w x z L:=excludes_original _
theorem excludes_tile_65_26_any:¬CutInstance (10:Fin 17) E S w x z L:=excludes_original _
theorem excludes_tile_65_7_any:¬CutInstance (11:Fin 17) E S w x z L:=excludes_original _
theorem excludes_tile_65_9_any:¬CutInstance (12:Fin 17) E S w x z L:=excludes_original _
theorem excludes_tile_70_1_any:¬CutInstance (13:Fin 17) E S w x z L:=excludes_original _
theorem excludes_tile_70_2_any:¬CutInstance (14:Fin 17) E S w x z L:=excludes_original _
theorem excludes_tile_77_2_any:¬CutInstance (15:Fin 17) E S w x z L:=excludes_original _
theorem excludes_tile_78_3_any:¬CutInstance (16:Fin 17) E S w x z L:=excludes_original _
end SparseHalfSuite.ColoredCuts.FlagEncoder
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.excludes_original
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.excludes_allocated
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.excludes_regional_leaf
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.beta_below_original_leaf
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.excludes_74_large
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.excludes_74_small
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.excludes_75_large
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.excludes_75_small
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.excludes_patch_14_any
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.excludes_patch_71_any
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.excludes_tile_44_10_any
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.excludes_tile_44_11_any
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.excludes_tile_44_13_any
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.excludes_tile_44_35_any
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.excludes_tile_65_26_any
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.excludes_tile_65_7_any
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.excludes_tile_65_9_any
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.excludes_tile_70_1_any
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.excludes_tile_70_2_any
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.excludes_tile_77_2_any
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.excludes_tile_78_3_any
