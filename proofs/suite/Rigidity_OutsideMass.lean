import Rigidity_OutsidePattern
open MeasureTheory Set Finset Filter
namespace SparseHalfSuite.Graphon
noncomputable section
variable {X J : Type} [MeasurableSpace X] [Fintype J] [LinearOrder J]
namespace PatternTriangle
variable {m : ℕ}

theorem outside_row (C : PatternTriangle J m) (μ : Measure X) {W : X×X→ℝ} (B : J→Set X)
    (pos : 0<m) (card : ∀ᵐ y ∂μ,(membershipPattern B y).card=m) (i : Fin 3) (x : X) (hx : x∈C.part B i)
    (off : ∀ᵐ y ∂μ,0<W (x,y) → Disjoint (membershipPattern B x) (membershipPattern B y))
    (sat : μ (({y | Disjoint (membershipPattern B y) (C.shape i)} \ C.pair B i) \ neighbours W x)=0) :
    C.outer B i =ᵐ[μ] (neighbours W x \ C.pair B i) := by
  let U:={y | Disjoint (membershipPattern B y) (C.shape i)}
  have outside : ∀ᵐ y ∂μ,y∉((U \ C.pair B i) \ neighbours W x):=by simpa only [ae_iff,not_not,Set.setOf_mem_eq] using sat
  filter_upwards [card,off,outside] with y count allowed live
  apply propext
  change y∈C.outer B i ↔ y∈neighbours W x \ C.pair B i
  constructor
  · intro h
    have away : y∉C.pair B i:=by rintro (a|b);exact h.2.2 _ a;exact h.2.2 _ b
    exact ⟨by by_contra no;exact live ⟨⟨h.2.1,away⟩,no⟩,away⟩
  · intro h
    have dis:=(allowed h.1).symm
    rw [show membershipPattern B x=C.shape i from hx] at dis
    refine ⟨count,dis,?_⟩
    intro j eq
    rcases (by decide : ∀ a b : Fin 3,b=a ∨ b=a+1 ∨ b=a+2) i j with rfl|rfl|rfl
    · rw [eq,Finset.disjoint_self_iff_empty] at dis
      have n:=C.size j;rw [dis,Finset.card_empty] at n;omega
    · exact h.2 (Or.inl eq)
    · exact h.2 (Or.inr eq)

theorem outer_budget (C : PatternTriangle J m) (μ : Measure X) [IsProbabilityMeasure μ] {W : X×X→ℝ}
    (wm : Measurable W) (wb : ∀ p,W p∈Set.Icc 0 1) (sy : ∀ᵐ p ∂(μ.prod μ),W p=W p.swap)
    (triangle : ∫ p,triangleTerm W p ∂((μ.prod μ).prod μ)=0) (regular : ∀ᵐ x ∂μ,degree μ W x=kernelAlpha μ W)
    (B : J→Set X) (stable : ∀ j,stableSet μ W (B j)) (size : Fintype.card J=3*m) (pos : 0<m)
    (cover : ∀ᵐ x ∂μ,multiplicity B x=(m:ℝ)) (i : Fin 3) (positive : 0<μ.real (C.part B i))
    (sat : ∀ᵐ x ∂μ,x∈C.part B i → μ (({y | Disjoint (membershipPattern B y) (C.shape i)} \ C.pair B i) \ neighbours W x)=0) :
    stableSet μ W (C.outer B i) ∧ μ.real (C.outer B i)=kernelAlpha μ W-localAlpha μ W (C.pair B i) := by
  have info:=finite_pattern_cover μ B stable m cover
  have off:=Measure.ae_ae_of_ae_prod info.2.2
  have row:=row_pair_alpha μ wm wb sy triangle regular B stable size cover (C.size i) (C.size (i+1)) (C.size (i+2))
    (C.apart _ _ ((by decide : ∀ j : Fin 3,j≠j+1) i)) (C.apart _ _ ((by decide : ∀ j : Fin 3,j≠j+2) i))
    (C.apart _ _ ((by decide : ∀ j : Fin 3,j+1≠j+2) i))
  have dom:=(independence_degree_saturation μ wm wb triangle regular).1
  obtain ⟨x,hx,s,restriction,alpha,votes⟩:=typical_in_part μ positive (sat.and (off.and (dom.and row)))
  have eq:=C.outside_row μ B pos info.2.1 i x hx restriction (s hx)
  have incl : ∀ᵐ y ∂μ,y∈C.outer B i → y∈neighbours W x:=eq.mono fun _ h hmem=>((Iff.of_eq h).mp hmem).1
  have pm : MeasurableSet (C.pair B i):=(info.1 _).union (info.1 _)
  have split:=measureReal_diff_add_inter (μ:=μ) (s:=neighbours W x) pm
  have inner : μ.real (neighbours W x∩C.pair B i)=localAlpha μ W (C.pair B i):=votes hx
  rw [←measureReal_congr eq,inner,alpha.2] at split
  refine ⟨⟨C.measurable_outer B (fun j=>(stable j).1) i,?_⟩,by linarith only [split]⟩
  filter_upwards [alpha.1.2,Measure.quasiMeasurePreserving_fst.ae incl,Measure.quasiMeasurePreserving_snd.ae incl] with p st first second
  exact fun l r=>st (first l) (second r)
end PatternTriangle
end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.PatternTriangle.outside_row
#print axioms SparseHalfSuite.Graphon.PatternTriangle.outer_budget
