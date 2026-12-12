import Rigidity_ColourAtomMass
import Rigidity_KernelRowMetric
open MeasureTheory Set Filter
namespace SparseHalfSuite.Graphon
noncomputable section
variable {X : Type} [MeasurableSpace X]

/-- At a half-regular interface, the expected codegree saturates its upper
bound. Every nonedge consequently sees the full half mass in common. -/
theorem saturated_cross_codegree (μ : Measure X) [IsProbabilityMeasure μ] {W : X×X→ℝ}
    (wm : Measurable W) (wb : ∀ p,W p∈Icc 0 1) (sy : ∀ᵐ p ∂(μ.prod μ),W p=W p.swap)
    (tr : ∫ p,triangleTerm W p ∂((μ.prod μ).prod μ)=0) (B C : Set X) (cm : MeasurableSet C)
    (m : ℝ) (size : μ.real B=2*m) (reg : ∀ᵐ z ∂μ,z∈C → degree (μ.restrict B) W z=m) :
    ∀ᵐ x ∂μ,degree (μ.restrict B) W x=m → degree (μ.restrict C) W x=m →
    ∀ᵐ y ∂μ.restrict B,commonDegree (μ.restrict C) W (x,y)=m*(1-W (x,y)) := by
  filter_upwards [Measure.ae_ae_of_ae_prod (disjoint_neighbors μ wm wb tr)] with x dis
  intro b c
  let f y := W (x,y)
  let g y := commonDegree (μ.restrict C) W (x,y)
  have fm : Measurable f := wm.comp measurable_prodMk_left
  have fi := bounded_integrable (μ.restrict B) fm (fun y=>wb (x,y))
  have gbound y : g y∈Icc 0 m := by
    refine ⟨integral_nonneg (fun z=>mul_nonneg (wb _).1 (wb _).1),?_⟩
    rw [←c]
    exact integral_mono (bounded_integrable (μ.restrict C) (fm.mul (wm.comp measurable_prodMk_left))
      (fun z=>⟨mul_nonneg (wb _).1 (wb _).1,(mul_le_of_le_one_right (wb _).1 (wb _).2).trans (wb _).2⟩))
      (bounded_integrable (μ.restrict C) fm (fun z=>wb (x,z))) (fun z=>mul_le_of_le_one_right (wb _).1 (wb _).2)
  have gi := bounded_integrable (μ.restrict B) ((common_measurable (μ.restrict C) wm).comp measurable_prodMk_left) gbound
  have cmp : g≤ᵐ[μ.restrict B] (fun y=>m*(1-f y)) := by
    filter_upwards [ae_restrict_of_ae (s:=B) dis] with y pair
    by_cases edge : 0<W (x,y)
    · have zero : g y=0 := by
        apply integral_eq_zero_of_ae
        filter_upwards [ae_restrict_of_ae (s:=C) (pair edge)] with z apart
        change W (x,z)*W (y,z)=0
        by_cases pos : 0<W (x,z)
        · rw [le_antisymm (not_lt.mp (fun h=>apart ⟨pos,h⟩)) (wb _).1,mul_zero]
        · rw [le_antisymm (not_lt.mp pos) (wb _).1,zero_mul]
      rw [zero];exact mul_nonneg ((gbound y).1.trans (gbound y).2) (sub_nonneg.mpr (wb _).2)
    · have z := le_antisymm (not_lt.mp edge) (wb _).1
      simpa only [f,z,sub_zero,mul_one] using (gbound y).2
  have fub := weighted_rows μ wm wb sy B C f fm (fun y=>wb (x,y))
  have val : (∫ y,g y ∂μ.restrict B)=m*m := by
    have same y : g y=∫ z in C,W (y,z)*f z ∂μ := by
      unfold g commonDegree;apply integral_congr_ae;exact Eventually.of_forall fun z=>mul_comm _ _
    simp_rw [same];rw [fub]
    have eq : (fun z=>degree (μ.restrict B) W z*f z)=ᵐ[μ.restrict C] fun z=>m*f z :=
      (ae_restrict_iff' cm).mpr (reg.mono fun z yes h=>by change degree (μ.restrict B) W z*f z=m*f z;rw [yes h])
    rw [integral_congr_ae eq,integral_const_mul];change m*degree (μ.restrict C) W x=m*m;rw [c]
  apply (integral_eq_iff_of_ae_le gi (((integrable_const 1).sub fi).const_mul m) cmp).mp
  change (∫ y,g y ∂μ.restrict B)=∫ y,m*(1-f y) ∂μ.restrict B
  rw [val,integral_const_mul,integral_sub (integrable_const _) fi,integral_const,smul_eq_mul,mul_one,measureReal_restrict_apply_univ,size]
  change m*m=m*(2*m-degree (μ.restrict B) W x);rw [b];ring
end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.saturated_cross_codegree
