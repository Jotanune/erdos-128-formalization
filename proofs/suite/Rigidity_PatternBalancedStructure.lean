import Rigidity_PatternBalancedLaw
open MeasureTheory Set Finset Filter
namespace SparseHalfSuite.Graphon
noncomputable section
variable {X J : Type} [MeasurableSpace X] [Fintype J] [LinearOrder J]
namespace PatternTriangle
variable {m : ℕ}

theorem zero_surplus_order (C : PatternTriangle J m) (μ : Measure X) [IsProbabilityMeasure μ] {W : X×X→ℝ}
    (wm : Measurable W) (wb : ∀ p,W p∈Set.Icc 0 1) (sy : ∀ᵐ p ∂(μ.prod μ),W p=W p.swap)
    (triangle : ∫ p,triangleTerm W p ∂((μ.prod μ).prod μ)=0)
    (regular : ∀ᵐ x ∂μ,degree μ W x=1/3) (alpha : kernelAlpha μ W=1/3)
    (B : J→Set X) (stable : ∀ j,stableSet μ W (B j)) (weights : ∀ j,μ.real (B j)=1/3)
    (two : 2≤m) (size : Fintype.card J=3*m) (cover : ∀ᵐ x ∂μ,multiplicity B x=(m:ℝ))
    (positive : ∀ i,0<μ.real (C.part B i)) (zero : (∑ i,C.slack μ W B i)=0) :
    let F:=C.part B
    let d:=C.outDegree μ W B
    let b:=μ.real (F 0)
    (∀ i,μ.real (F i)=b) ∧ (∀ i,localAlpha μ W (C.pair B i)=b) ∧
    (∀ i,∀ᵐ x ∂μ,x∈F i → d i x+degree (μ.restrict (F (i+2))) W x=b) ∧
    (∀ i j,Measure.map (d i) (μ.restrict (F i))=Measure.map (d j) (μ.restrict (F j))) ∧
    (∀ i,∀ᵐ x ∂μ,∀ᵐ y ∂μ,x∈F i → y∈F (i+1) →
      (d (i+1) y<d i x → W (x,y)=1) ∧ (d i x<d (i+1) y → W (x,y)=0)) := by
  intro F d b
  have reg:=regular.mono (fun _ h=>h.trans alpha.symm)
  have ext:=C.balanced_exterior μ wm wb sy triangle reg B stable weights alpha two size cover positive zero
  have same (i : Fin 3) : μ.real (F i)=b := by
    have a:= (ext 0).1
    have c:= (ext 2).1
    fin_cases i
    · rfl
    · exact a.symm
    · exact c
  have caps (i : Fin 3):localAlpha μ W (C.pair B i)=b := (ext i).2.1.trans (same i)
  have slack (i : Fin 3) : C.slack μ W B i=0 := by
    have uq:=measureReal_union (μ:=μ) (C.parts_disjoint B (by omega) ((by decide : ∀ j : Fin 3,j+1≠j+2) i))
      (C.part_stable μ B stable (by omega) (i+2)).1
    change μ.real (C.pair B i)=μ.real (F (i+1))+μ.real (F (i+2)) at uq
    unfold PatternTriangle.slack
    rw [uq,caps,same,same,same];ring
  have rows (i : Fin 3) : ∀ᵐ x ∂μ,x∈F i → d i x+degree (μ.restrict (F (i+2))) W x=b := by
    filter_upwards [C.triple_degree μ wm wb sy triangle reg B stable (by omega) size cover i] with x row
    intro hx
    have e:=row hx
    change d i x+degree (μ.restrict (F (i+2))) W x=(∑ j,μ.real (F j))-2*μ.real (F i)+C.slack μ W B i at e
    simpa only [Fin.sum_univ_three,same,slack,add_zero,show b+b+b-2*b=b by ring] using e
  have down:=C.balanced_descends μ wm wb triangle B same rows
  exact ⟨same,caps,rows,C.balanced_pushforward μ wm wb sy B stable (by omega) same caps down,
    C.distinct_levels μ wm wb sy triangle reg B stable size cover d down⟩
end PatternTriangle
end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.PatternTriangle.zero_surplus_order
