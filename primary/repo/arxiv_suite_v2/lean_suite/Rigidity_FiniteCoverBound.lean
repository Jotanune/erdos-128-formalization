import Rigidity_ThreeExteriorColours
import Rigidity_OccurrenceGraphon
open MeasureTheory Set Finset Filter
namespace SparseHalfSuite.Graphon
noncomputable section
variable {X J : Type} [MeasurableSpace X] [Fintype J] [LinearOrder J]

theorem finite_marked_cost (classification : RegulatedFourTargets) (catalogue : TwelveCensus)
    (μ : Measure X) [IsProbabilityMeasure μ] {W : X×X→ℝ} (wm : Measurable W) (wb : ∀ p,W p∈Set.Icc 0 1)
    (sy : ∀ᵐ p ∂(μ.prod μ),W p=W p.swap) (triangle : ∫ t,triangleTerm W t ∂((μ.prod μ).prod μ)=0)
    (regular : ∀ᵐ x ∂μ,degree μ W x=1/3) (alpha : kernelAlpha μ W=1/3)
    (B : J→Set X) (stable : ∀ j,stableSet μ W (B j)) (weights : ∀ j,μ.real (B j)=1/3)
    {m : ℕ} (pos : 0<m) (size : Fintype.card J=3*m) (cover : ∀ᵐ x ∂μ,multiplicity B x=(m:ℝ)) :
    kernelBeta μ W≤23/1152 := by
  classical
  by_cases one : m=1
  · subst m
    let e : Fin 3≃J:=Fintype.equivOfCardEq (by rw [size,Fintype.card_fin])
    have single : ∀ᵐ x ∂μ,multiplicity (fun i=>B (e i)) x=1 := by
      filter_upwards [cover] with x hx
      have ex:=e.sum_comp (fun j=>(B j).indicator (fun _=>(1:ℝ)) x)
      exact ex.trans (by simpa using hx)
    obtain ⟨c,clean⟩:=single_cover_colours μ _ (fun j=>stable (e j)) single
    exact (regular_three_colour_half μ wm wb sy triangle c clean alpha regular).trans (by norm_num)
  have two : 2≤m:=by omega
  by_cases all : ∀ C : PatternTriangle J m,(∀ i,0<μ.real (C.part B i)) → 0<∑ i,C.slack μ W B i
  · exact positive_surplus_cost classification catalogue μ wm wb sy triangle regular alpha B stable pos size cover all
  push_neg at all
  obtain ⟨C,live,low⟩:=all
  have reg:=regular.mono (fun _ h=>h.trans alpha.symm)
  have non (i : Fin 3) : 0≤C.slack μ W B i := by
    have card : 1<(C.shape i).card:=by rw [C.size];omega
    obtain ⟨a,ha,b,hb,ab⟩:=Finset.one_lt_card.mp card
    have facts:=hub_pair_exhaustion μ wm wb sy triangle reg B stable weights alpha size cover
      (C.size i) (C.size (i+1)) (C.size (i+2)) (C.apart _ _ ((by decide : ∀ j : Fin 3,j≠j+1) i))
      (C.apart _ _ ((by decide : ∀ j : Fin 3,j≠j+2) i)) (C.apart _ _ ((by decide : ∀ j : Fin 3,j+1≠j+2) i))
      ab ha hb (live i)
    exact sub_nonneg.mpr facts.2.1
  have zero:=low.antisymm (Finset.sum_nonneg fun i _=>non i)
  obtain ⟨c,clean⟩:=C.three_exterior_colours μ wm wb sy triangle regular alpha B stable weights two size cover live zero
  exact (regular_three_colour_half μ wm wb sy triangle c clean alpha regular).trans (by norm_num)

theorem finite_marked_window {J : Type} [Fintype J] [LinearOrder J]
    (classification : RegulatedFourTargets) (catalogue : TwelveCensus) (compactness : KernelCutCompactness)
    (counting : StarBookCounting) {m : ℕ} (pos : 0<m) (size : Fintype.card J=3*m)
    {b : ℝ} (strict : 23/1152<b) :
    ∃ η : ℝ,0<η ∧ ∀ U : ℝ×ℝ→ℝ, AdmissibleKernel U →
      (∀ᵐ x ∂levelMeasure,1/3-η≤degree levelMeasure U x) → kernelAlpha levelMeasure U≤1/3+η →
      ∀ D : J→Set ℝ, (∀ j,stableSet levelMeasure U (D j)) → (∀ j,1/3-η≤levelMeasure.real (D j)) →
      (∀ᵐ x ∂levelMeasure,multiplicity D x≤(m:ℝ)) → kernelBeta levelMeasure U<b := by
  by_contra! h
  let middle:=(23/1152+b)/2
  have lo : 23/1152<middle:=by dsimp [middle];linarith
  have hi : middle<b:=by dsimp [middle];linarith
  obtain ⟨W,hw,rg,al,cost,B,sets,cover⟩:=marked_third_limit (J:=J) compactness counting size (b:=middle) (by
    intro η ep
    obtain ⟨U,hu,low,high,D,ind,mass,cap,fails⟩:=h η ep
    exact ⟨U,hu,low,high,hi.trans_le fails,D,ind,mass,cap⟩)
  have bound:=finite_marked_cost classification catalogue levelMeasure hw.meas hw.range hw.sym hw.triangle rg al
    (fun j=>(B j).val) (fun j=>(sets j).1) (fun j=>(sets j).2) pos size cover
  exact lo.not_ge (cost.trans bound)
end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.finite_marked_cost
#print axioms SparseHalfSuite.Graphon.finite_marked_window
