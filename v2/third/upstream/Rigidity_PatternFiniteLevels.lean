import Rigidity_PatternHeights
import Rigidity_PatternOrder
open MeasureTheory Set Finset Filter
namespace SparseHalfSuite.Graphon
noncomputable section
variable {X J : Type} [MeasurableSpace X] [Fintype J] [LinearOrder J]
namespace PatternTriangle
variable {m : ℕ}

/-- A positive total surplus gives a finite measurable step description on
the entire three-part block, even if its underlying space has no atoms. -/
theorem finite_positive_block (C : PatternTriangle J m) (μ : Measure X) [IsProbabilityMeasure μ]
    {W : X×X→ℝ} (wm : Measurable W) (wb : ∀ p,W p∈Set.Icc 0 1)
    (sy : ∀ᵐ p ∂(μ.prod μ),W p=W p.swap)
    (triangle : ∫ p,triangleTerm W p ∂((μ.prod μ).prod μ)=0)
    (regular : ∀ᵐ x ∂μ,degree μ W x=kernelAlpha μ W)
    (B : J→Set X) (stable : ∀ j,stableSet μ W (B j))
    (pos : 0<m) (size : Fintype.card J=3*m) (cover : ∀ᵐ x ∂μ,multiplicity B x=(m:ℝ))
    (surplus : 0<∑ i,C.slack μ W B i) :
    ∃ (H : Fin 3→X→ℤ) (L : Fin 3→Finset ℤ),
      (∀ i x,H i x∈L i) ∧ (∀ i k,MeasurableSet {x | H i x=k}) ∧
      (∀ i,stableSet μ W (C.part B i)) ∧ ∀ i,∀ᵐ x ∂μ,∀ᵐ y ∂μ,
        x∈C.part B i → y∈C.part B (i+1) → W (x,y)=(if H (i+1) y<H i x then 1 else 0) := by
  let F:=C.part B
  let s:=C.slack μ W B
  let ε:=(∑ i,s i)/3
  have ep : 0<ε := by dsimp [ε,s];linarith
  let base i:=μ.real (F i)+cyclicOffset s i
  let upper i:=(μ.restrict (F (i+1))).real Set.univ
  let L i:=Finset.Icc ⌊base i/ε⌋ ⌊(upper i+base i)/ε⌋
  let H:=pairHeight μ W F s
  refine ⟨H,L,?_,height_cell_measurable μ wm F s,?_,?_⟩
  · intro i x
    have d:=degree_range (μ.restrict (F (i+1))) wm wb x
    have lo : base i≤pairScore μ W F s i x := by dsimp [base,pairScore];linarith only [d.1]
    have hi : pairScore μ W F s i x≤upper i+base i := by dsimp [upper,base,pairScore];linarith only [d.2]
    exact Finset.mem_Icc.mpr ⟨Int.floor_mono (div_le_div_of_nonneg_right lo ep.le),
      Int.floor_mono (div_le_div_of_nonneg_right hi ep.le)⟩
  · intro i
    obtain ⟨j,hj⟩:=Finset.card_pos.mp (lt_of_lt_of_eq pos (C.size i).symm)
    refine stable_subset μ (stable j) (measurable_patternFibre (fun k=>(stable k).1) _) ?_
    intro x h;exact (mem_membershipPattern B x j).mp ((show membershipPattern B x=C.shape i from h).symm ▸ hj)
  · have descent:=oriented_pair_heights μ wm wb triangle F s surplus (C.triple_degree μ wm wb sy triangle regular B stable pos size cover)
    intro i
    apply C.ordered_interfaces μ wm wb sy triangle regular B stable size cover H _ i
    intro j;exact (descent j).mono (fun _ d hj _ edge=>d hj edge)
end PatternTriangle
end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.PatternTriangle.finite_positive_block
