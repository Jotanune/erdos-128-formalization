import Rigidity_PatternPatch
open MeasureTheory Set Finset Filter
namespace SparseHalfSuite.Graphon
noncomputable section
variable {X J : Type} [MeasurableSpace X] [Fintype J] [LinearOrder J]

def PatternTriangle.of_three {m : ℕ} (P Q R : Finset J) (p : P.card=m) (q : Q.card=m) (r : R.card=m)
    (pq : Disjoint P Q) (pr : Disjoint P R) (qr : Disjoint Q R) : PatternTriangle J m where
  shape:=![P,Q,R]
  size:=by intro i;fin_cases i <;> first | exact p | exact q | exact r
  apart:=by
    intro i j ij;fin_cases i <;> fin_cases j <;> first
      | exact False.elim (ij rfl) | exact pq | exact pr | exact qr | exact pq.symm | exact pr.symm | exact qr.symm

theorem finite_pattern_interface (μ : Measure X) [IsProbabilityMeasure μ] {W : X×X→ℝ}
    (wm : Measurable W) (wb : ∀ p,W p∈Set.Icc 0 1)
    (sy : ∀ᵐ p ∂(μ.prod μ),W p=W p.swap)
    (triangle : ∫ t,triangleTerm W t ∂((μ.prod μ).prod μ)=0)
    (regular : ∀ᵐ x ∂μ,degree μ W x=kernelAlpha μ W)
    (B : J→Set X) (stable : ∀ j,stableSet μ W (B j))
    {m : ℕ} (pos : 0<m) (size : Fintype.card J=3*m) (cover : ∀ᵐ x ∂μ,multiplicity B x=(m:ℝ))
    (surplus : ∀ C : PatternTriangle J m,(∀ i,0<μ.real (C.part B i)) → 0<∑ i,C.slack μ W B i)
    (P Q : Finset J) : ∃ D : InterfacePatch X,D.Fits μ W (patternFibre B P) (patternFibre B Q) := by
  obtain ⟨meas,card,off⟩:=finite_pattern_cover μ B stable m cover
  let F:=patternFibre B
  have null (S : Finset J) (bad : ¬0<μ.real (F S)) : ∀ᵐ x ∂μ,x∉F S := by
    have zero : μ.real (F S)=0 := le_antisymm (not_lt.mp bad) measureReal_nonneg
    have small : μ (F S)=0 := ((measureReal_eq_zero_iff (measure_ne_top μ _)).mp zero)
    simpa [ae_iff] using small
  by_cases hp : 0<μ.real (F P)
  swap
  · refine ⟨InterfacePatch.constant false,?_⟩
    filter_upwards [null P hp] with x miss;exact Eventually.of_forall fun _ h _=>False.elim (miss h)
  by_cases hq : 0<μ.real (F Q)
  swap
  · refine ⟨InterfacePatch.constant false,Eventually.of_forall ?_⟩
    intro x;exact (null Q hq).mono fun _ miss _ h=>False.elim (miss h)
  have sizeOf (S : Finset J) (live : 0<μ.real (F S)) : S.card=m := by
    obtain ⟨x,hx,cx⟩:=typical_in_part μ live card
    rw [←show membershipPattern B x=S from hx];exact cx
  have p:=sizeOf P hp;have q:=sizeOf Q hq
  by_cases dis : Disjoint P Q
  swap
  · refine ⟨InterfacePatch.constant false,?_⟩
    filter_upwards [Measure.ae_ae_of_ae_prod off] with x row
    filter_upwards [row] with y pair
    intro hx hy
    apply le_antisymm _ (wb _).1
    apply le_of_not_gt;intro edge
    have bad : Disjoint (membershipPattern B x) (membershipPattern B y):=pair edge
    rw [show membershipPattern B x=P from hx,show membershipPattern B y=Q from hy] at bad
    exact dis bad
  let R:=(P∪Q)ᶜ
  by_cases hr : 0<μ.real (F R)
  swap
  · have zero : μ.real (F R)=0 := le_antisymm (not_lt.mp hr) measureReal_nonneg
    refine ⟨InterfacePatch.constant true,?_⟩
    filter_upwards [absent_fibre_complete μ wm wb sy triangle regular B stable size cover] with x row
    filter_upwards [row] with y pair
    intro hx hy
    simp only [show membershipPattern B x=P from hx,show membershipPattern B y=Q from hy] at pair
    exact pair dis zero
  have pr : Disjoint P R := Finset.disjoint_left.mpr fun k pk rk=>(Finset.mem_compl.mp rk) (mem_union_left _ pk)
  have qr : Disjoint Q R := Finset.disjoint_left.mpr fun k qk rk=>(Finset.mem_compl.mp rk) (mem_union_right _ qk)
  let C:=PatternTriangle.of_three P Q R p q (sizeOf R hr) dis pr qr
  have live i : 0<μ.real (C.part B i) := by fin_cases i <;> first | exact hp | exact hq | exact hr
  exact C.finite_pair_patch μ wm wb sy triangle regular B stable pos size cover (surplus C live) 0

theorem positive_pattern_step (μ : Measure X) [IsProbabilityMeasure μ] {W : X×X→ℝ}
    (wm : Measurable W) (wb : ∀ p,W p∈Set.Icc 0 1)
    (sy : ∀ᵐ p ∂(μ.prod μ),W p=W p.swap)
    (triangle : ∫ t,triangleTerm W t ∂((μ.prod μ).prod μ)=0)
    (regular : ∀ᵐ x ∂μ,degree μ W x=kernelAlpha μ W)
    (B : J→Set X) (stable : ∀ j,stableSet μ W (B j))
    {m : ℕ} (pos : 0<m) (size : Fintype.card J=3*m) (cover : ∀ᵐ x ∂μ,multiplicity B x=(m:ℝ))
    (surplus : ∀ C : PatternTriangle J m,(∀ i,0<μ.real (C.part B i)) → 0<∑ i,C.slack μ W B i) :
    Nonempty (BinaryStep μ W) := by
  choose D fits using finite_pattern_interface μ wm wb sy triangle regular B stable pos size cover surplus
  have meas:=measurable_patternFibre (fun j=>(stable j).1)
  apply finite_common_refinement μ W (membershipPattern B) meas D
  intro i j;exact (D i j).on_product μ wm (meas i) (meas j) (fits i j)
end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.finite_pattern_interface
#print axioms SparseHalfSuite.Graphon.positive_pattern_step
