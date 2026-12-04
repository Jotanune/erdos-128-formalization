import Rigidity_PatternTriple
import Rigidity_PatternExhaustion
open MeasureTheory Set Finset Filter
namespace SparseHalfSuite.Graphon
noncomputable section
variable {X J : Type} [MeasurableSpace X] [Fintype J] [LinearOrder J]
namespace PatternTriangle
variable {m : ℕ}

theorem part_stable (C : PatternTriangle J m) (μ : Measure X) {W : X×X→ℝ}
    (B : J→Set X) (stable : ∀ j,stableSet μ W (B j)) (pos : 0<m) (i : Fin 3) :
    stableSet μ W (C.part B i) := by
  obtain ⟨j,hj⟩:=Finset.card_pos.mp (lt_of_lt_of_eq pos (C.size i).symm)
  refine stable_subset μ (stable j) (measurable_patternFibre (fun k=>(stable k).1) _) ?_
  intro x h;exact (mem_membershipPattern B x j).mp ((show membershipPattern B x=C.shape i from h).symm ▸ hj)

theorem local_part_le (μ : Measure X) [IsProbabilityMeasure μ] {W : X×X→ℝ}
    {A T : Set X} (st : stableSet μ W A) (sub : A⊆T) : μ.real A≤localAlpha μ W T := by
  let V := {v : ℝ | ∃ Z : Set X,stableSet μ W Z ∧ Z⊆T ∧ μ.real Z=v}
  change μ.real A≤sSup V
  apply le_csSup
  · refine ⟨1,?_⟩;intro u hu;obtain ⟨Z,_,_,hz⟩:=hu;rw [←hz]
    exact (measureReal_mono (Set.subset_univ Z)).trans_eq (by simp)
  · exact ⟨_,st,sub,rfl⟩

set_option maxHeartbeats 320000 in
/-- Zero total surplus forces three equal positive masses. Almost every
vertex of each part is adjacent throughout its whole compatible exterior. -/
theorem balanced_exterior (C : PatternTriangle J m) (μ : Measure X) [IsProbabilityMeasure μ]
    {W : X×X→ℝ} (wm : Measurable W) (wb : ∀ p,W p∈Set.Icc 0 1)
    (sy : ∀ᵐ p ∂(μ.prod μ),W p=W p.swap)
    (triangle : ∫ p,triangleTerm W p ∂((μ.prod μ).prod μ)=0)
    (regular : ∀ᵐ x ∂μ,degree μ W x=kernelAlpha μ W)
    (B : J→Set X) (stable : ∀ j,stableSet μ W (B j)) (mass : ∀ j,μ.real (B j)=1/3)
    (alpha : kernelAlpha μ W=1/3) (two : 2≤m) (size : Fintype.card J=3*m)
    (cover : ∀ᵐ x ∂μ,multiplicity B x=(m:ℝ)) (positive : ∀ i,0<μ.real (C.part B i))
    (balanced : (∑ i,C.slack μ W B i)=0) :
    ∀ i, μ.real (C.part B i)=μ.real (C.part B (i+1)) ∧ localAlpha μ W (C.pair B i)=μ.real (C.part B i) ∧
      ∀ᵐ x ∂μ,x∈C.part B i → μ (({y | Disjoint (membershipPattern B y) (C.shape i)} \ C.pair B i) \ neighbours W x)=0 := by
  let F:=C.part B
  let k i:=μ.real (C.pair B i)-localAlpha μ W (C.pair B i)
  have st:=C.part_stable μ B stable (by omega : 0<m)
  have cap (i : Fin 3) : k i≤μ.real (F i) ∧ (k i=μ.real (F i) →
      ∀ᵐ x ∂μ,x∈F i → μ (({y | Disjoint (membershipPattern B y) (C.shape i)} \ C.pair B i) \ neighbours W x)=0) := by
    have card2 : 1<(C.shape i).card := by rw [C.size];omega
    obtain ⟨a,ha,b,hb,ab⟩:=Finset.one_lt_card.mp card2
    have facts:=hub_pair_exhaustion μ wm wb sy triangle regular B stable mass alpha size cover
      (C.size i) (C.size (i+1)) (C.size (i+2)) (C.apart _ _ ((by decide : ∀ j : Fin 3,j≠j+1) i))
      (C.apart _ _ ((by decide : ∀ j : Fin 3,j≠j+2) i)) (C.apart _ _ ((by decide : ∀ j : Fin 3,j+1≠j+2) i))
      (P:=C.shape i) (Q:=C.shape (i+1)) (R:=C.shape (i+2)) ab ha hb (positive i)
    exact facts.2
  have non i : 0≤C.slack μ W B i := sub_nonneg.mpr (cap i).1
  have eq i : k i=μ.real (F i) := by
    have le:=Finset.single_le_sum (s:=Finset.univ) (fun j _=>non j) (Finset.mem_univ i)
    rw [balanced] at le
    exact le_antisymm (cap i).1 (sub_nonpos.mp le)
  have pairMass i : μ.real (C.pair B i)=μ.real (F (i+1))+μ.real (F (i+2)) :=
    measureReal_union (C.parts_disjoint B (by omega) ((by decide : ∀ j : Fin 3,j+1≠j+2) i)) (st _).1
  have chain i : μ.real (F i)≤μ.real (F (i+1)) := by
    have lo:=local_part_le μ (st (i+2)) (Set.subset_union_right (s:=F (i+1)) (t:=F (i+2)))
    have bill:=eq i
    change μ.real (C.pair B i)-localAlpha μ W (C.pair B i)=_ at bill
    change μ.real (F (i+2))≤localAlpha μ W (C.pair B i) at lo
    linarith only [lo,bill,pairMass i]
  intro i
  have twoSteps := (chain (i+1)).trans (chain (i+1+1))
  have around : i+1+1+1=i := (by decide : ∀ j : Fin 3,j+1+1+1=j) i
  rw [around] at twoSteps
  have same := (chain i).antisymm twoSteps
  have last := chain (i+1+1)
  rw [around,show i+1+1=i+2 from (by decide : ∀ j : Fin 3,j+1+1=j+2) i] at last
  have next := last.trans (chain i)
  have third := chain (i+1)
  rw [show i+1+1=i+2 from (by decide : ∀ j : Fin 3,j+1+1=j+2) i] at third
  have bill:=eq i
  change μ.real (C.pair B i)-localAlpha μ W (C.pair B i)=_ at bill
  exact ⟨same,by linarith only [bill,pairMass i,same,next,third],(cap i).2 (eq i)⟩
end PatternTriangle
end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.PatternTriangle.part_stable
#print axioms SparseHalfSuite.Graphon.PatternTriangle.local_part_le
#print axioms SparseHalfSuite.Graphon.PatternTriangle.balanced_exterior
