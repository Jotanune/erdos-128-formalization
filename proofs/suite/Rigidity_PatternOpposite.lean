import Rigidity_PatternPartition
open MeasureTheory Set Filter Finset
namespace SparseHalfSuite.Graphon
noncomputable section
variable {X J : Type} [MeasurableSpace X] [Fintype J] [DecidableEq J]

/-- For disjoint colours all common neighbours belong, up to null sets, to
the unique remaining m-pattern. This includes fibres of zero measure. -/
theorem fibre_common_bound (μ : Measure X) [IsProbabilityMeasure μ] {W : X×X→ℝ}
    (wm : Measurable W) (wb : ∀ p,W p∈Set.Icc 0 1) (B : J→Set X)
    (stable : ∀ j,stableSet μ W (B j)) {m : ℕ} (size : Fintype.card J=3*m)
    (cover : ∀ᵐ x ∂μ,multiplicity B x=(m:ℝ)) :
    ∀ᵐ x ∂μ,∀ᵐ y ∂μ, Disjoint (membershipPattern B x) (membershipPattern B y) →
      degree (μ.restrict (neighbours W x)) W y≤
        μ.real (patternFibre B (membershipPattern B x∪membershipPattern B y)ᶜ) := by
  obtain ⟨meas,card,off⟩:=finite_pattern_cover μ B stable m cover
  have rows:=Measure.ae_ae_of_ae_prod off
  filter_upwards [rows,card] with x rx cx
  filter_upwards [rows,card] with y ry cy
  intro dis
  let V:=patternFibre B (membershipPattern B x∪membershipPattern B y)ᶜ
  let N:=neighbours W x
  have vm : MeasurableSet V := meas _
  have nm : MeasurableSet N := (wm.comp measurable_prodMk_left) (measurableSet_Ioi (a:=0))
  have cmp : ∀ᵐ z ∂μ,N.indicator (fun z=>W (y,z)) z≤V.indicator (fun _=>(1:ℝ)) z := by
    filter_upwards [card,rx,ry] with z cz xz yz
    by_cases nz : z∈N
    · rw [indicator_of_mem nz]
      by_cases good : 0<W (y,z)
      · have member : z∈V := opposite_pattern size cx cy cz dis (xz nz) (yz good)
        rw [indicator_of_mem member];exact (wb _).2
      · exact (le_of_not_gt good).trans (indicator_nonneg (fun _ _=>zero_le_one) _)
    · rw [indicator_of_notMem nz];exact indicator_nonneg (fun _ _=>zero_le_one) _
  have bound:=integral_mono_ae ((bounded_integrable μ (wm.comp measurable_prodMk_left) (fun z=>wb (y,z))).indicator nm)
    ((integrable_const (1:ℝ)).indicator vm) cmp
  rw [integral_indicator nm,integral_indicator_const _ vm,smul_eq_mul,mul_one] at bound
  exact bound

theorem absent_fibre_complete (μ : Measure X) [IsProbabilityMeasure μ] {W : X×X→ℝ}
    (wm : Measurable W) (wb : ∀ p,W p∈Set.Icc 0 1) (sy : ∀ᵐ p ∂(μ.prod μ),W p=W p.swap)
    (triangle : ∫ p,triangleTerm W p ∂((μ.prod μ).prod μ)=0)
    (regular : ∀ᵐ x ∂μ,degree μ W x=kernelAlpha μ W)
    (B : J→Set X) (stable : ∀ j,stableSet μ W (B j)) {m : ℕ} (size : Fintype.card J=3*m)
    (cover : ∀ᵐ x ∂μ,multiplicity B x=(m:ℝ)) :
    ∀ᵐ x ∂μ,∀ᵐ y ∂μ, Disjoint (membershipPattern B x) (membershipPattern B y) →
      μ.real (patternFibre B (membershipPattern B x∪membershipPattern B y)ᶜ)=0 → W (x,y)=1 := by
  have common:=fibre_common_bound μ wm wb B stable size cover
  have force:=maximal_row_neighbours μ wm wb sy triangle regular
  have bin:=Measure.ae_ae_of_ae_prod (independence_degree_saturation μ wm wb triangle regular).2
  filter_upwards [common,force,bin] with x bound row binary
  filter_upwards [bound,row,binary] with y cap dom bit
  intro dis empty
  have non : W (x,y)≠0 := by
    intro z
    have d:=dom z;have u:=cap dis;rw [empty] at u;exact d.not_ge u
  have pos := lt_of_le_of_ne (wb (x,y)).1 non.symm
  simpa [supportKernel,edges,pos] using bit
end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.fibre_common_bound
#print axioms SparseHalfSuite.Graphon.absent_fibre_complete
