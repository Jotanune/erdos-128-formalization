import Rigidity_KernelTwinRows

open MeasureTheory Set Filter
namespace SparseHalfSuite.Graphon
noncomputable section
variable {X : Type} [MeasurableSpace X]

theorem common_integral (μ : Measure X) [IsProbabilityMeasure μ] {W : X × X → ℝ}
    (hm : Measurable W) (hw : ∀ p,W p∈Icc 0 1) (sy : ∀ᵐ p ∂(μ.prod μ), W p=W p.swap)
    {D : ℝ} (reg : ∀ᵐ x ∂μ, degree μ W x=D) (x : X) :
    (∫ y, commonDegree μ W (x,y) ∂μ) = degree μ W x*D := by
  let f (y z : X) := W (x,z)*W (y,z)
  have m : Measurable (Function.uncurry f) :=
    (hm.comp (measurable_const.prodMk measurable_snd)).mul hm
  have int : Integrable (Function.uncurry f) (μ.prod μ) := bounded_integrable _ m (fun p =>
    ⟨mul_nonneg (hw _).1 (hw _).1,(mul_le_of_le_one_left (hw _).1 (hw _).2).trans (hw _).2⟩)
  have sym := Measure.ae_ae_of_ae_prod sy
  change (∫ y, ∫ z, f y z ∂μ ∂μ) = _
  rw [integral_integral_swap int]
  calc
    _ = ∫ z, W (x,z)*D ∂μ := by
      apply integral_congr_ae
      filter_upwards [sym,reg] with z hz dz
      dsimp [f]
      rw [integral_const_mul,← dz]
      congr 1
      exact integral_congr_ae (hz.mono fun _ eq=>eq.symm)
    _ = _ := integral_mul_const _ _

theorem common_atom_mass (μ : Measure X) [IsProbabilityMeasure μ] [IsSeparable μ]
    {W : X × X → ℝ} (hm : Measurable W) (hw : ∀ p,W p∈Icc 0 1)
    (sy : ∀ᵐ p ∂(μ.prod μ), W p=W p.swap) {c D : ℝ} (c0 : 0<c) (cD : c<D)
    (reg : ∀ᵐ x ∂μ, degree μ W x=D)
    (pairs : ∀ᵐ p ∂(μ.prod μ), (W p=0 ∧ (commonDegree μ W p=c ∨ commonDegree μ W p=D)) ∨
      (W p=1 ∧ commonDegree μ W p=0)) :
    let r := sectionTrace μ (measurable_edges hm)
    ∀ᵐ x ∂μ, 0 < μ.real {y | r y=r x} ∧ μ.real {y | r y=r x}=(D^2-c*(1-D))/(D-c) := by
  classical
  let r := sectionTrace μ (measurable_edges hm)
  obtain ⟨pos,twins⟩ := twin_row_law μ hm c0 cD reg pairs
  filter_upwards [reg,Measure.ae_ae_of_ae_prod pairs,twins,pos] with x dx cases rel live
  let cell := {y | r y=r x}
  have mc : MeasurableSet cell := measurable_fibre μ (measurable_edges hm) _
  let f := cell.indicator (fun _ => (1:ℝ))
  have fi : Integrable f μ := (integrable_const (1:ℝ)).indicator mc
  have fi1 : (∫ y,f y ∂μ)=μ.real cell := by simp [f,integral_indicator mc]
  have wi : Integrable (fun y=>W (x,y)) μ := bounded_integrable μ (hm.comp (measurable_const.prodMk measurable_id)) (fun y=>hw (x,y))
  have eq : (fun y=>commonDegree μ W (x,y)) =ᵐ[μ] fun y=>c*(1-W (x,y))+(D-c)*f y := by
    filter_upwards [cases,rel] with y pair iffxy
    have mem : y∈cell ↔ commonDegree μ W (x,y)=D := eq_comm.trans iffxy
    rcases pair with ⟨w,h|h⟩|⟨w,h⟩
    · have off : y∉cell := fun b=> (ne_of_lt cD) (h.symm.trans (mem.mp b))
      simp [f,off,w,h]
    · have on := mem.mpr h
      simp [f,on,w,h]
    · have off : y∉cell := fun b=>by have := mem.mp b;linarith
      simp [f,off,w,h]
  have bill := integral_congr_ae eq
  have exactBill := common_integral μ hm hw sy reg x
  have ci : Integrable (fun y=>c*(1-W (x,y))) μ := ((integrable_const (1:ℝ)).sub wi).const_mul c
  have di : Integrable (fun y=>(D-c)*f y) μ := fi.const_mul _
  rw [integral_add ci di,
    integral_const_mul, integral_const_mul, integral_sub (integrable_const _) wi,fi1] at bill
  change 0<μ.real cell ∧ μ.real cell=_
  refine ⟨(ENNReal.toReal_pos (ne_of_gt live) (measure_ne_top _ _)),(eq_div_iff (sub_ne_zero.mpr cD.ne')).mpr ?_⟩
  change (∫ y,commonDegree μ W (x,y) ∂μ) = c*((∫ _,(1:ℝ) ∂μ)-degree μ W x)+(D-c)*μ.real cell at bill
  rw [exactBill,dx] at bill
  simp at bill
  nlinarith only [bill]

end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.common_integral
#print axioms SparseHalfSuite.Graphon.common_atom_mass
