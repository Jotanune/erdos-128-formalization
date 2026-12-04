import Rigidity_ThirdRelabel
open MeasureTheory Set Filter
namespace SparseHalfSuite.Graphon
noncomputable section
variable {X : Type} [MeasurableSpace X]

/-- At degree equal to the independence ratio the support of a typical
row is a maximum independent set, and the graphon takes only the values zero and one. -/
theorem independence_degree_saturation (μ : Measure X) [IsProbabilityMeasure μ] {W : X×X→ℝ}
    (wm : Measurable W) (wb : ∀ p,W p∈Icc 0 1)
    (triangle : ∫ p,triangleTerm W p ∂((μ.prod μ).prod μ)=0)
    (regular : ∀ᵐ x ∂μ,degree μ W x=kernelAlpha μ W) :
    (∀ᵐ x ∂μ,stableSet μ W (neighbours W x) ∧ μ.real (neighbours W x)=kernelAlpha μ W) ∧
    W =ᵐ[μ.prod μ] supportKernel W := by
  obtain ⟨sm,sb,order,_⟩ := support_data wm wb
  have facts : ∀ᵐ x ∂μ,(stableSet μ W (neighbours W x) ∧ μ.real (neighbours W x)=kernelAlpha μ W) ∧
      (∀ᵐ y ∂μ,W (x,y)=supportKernel W (x,y)) := by
    filter_upwards [neighbours_stable μ wm wb triangle,regular] with x stable deg
    let h := fun y=>supportKernel W (x,y)
    have ih := bounded_integrable μ (sm.comp measurable_prodMk_left) (fun y=>sb (x,y))
    have iw := bounded_integrable μ (wm.comp measurable_prodMk_left) (fun y=>wb (x,y))
    have cap : (∫ y,h y ∂μ)=μ.real (neighbours W x) := by
      have same : h=(neighbours W x).indicator (fun _=>(1:ℝ)) := by
        funext y;by_cases e : (x,y)∈edges W
        · exact (indicator_of_mem e _).trans (indicator_of_mem (show y∈neighbours W x from e) (fun _=>(1:ℝ))).symm
        · exact (indicator_of_notMem e _).trans (indicator_of_notMem (show y∉neighbours W x from e) (fun _=>(1:ℝ))).symm
      rw [same,integral_indicator_const _ stable.1];simp
    have le : (fun y=>W (x,y))≤ᵐ[μ] h := Eventually.of_forall (fun y=>order (x,y))
    have lower := integral_mono_ae iw ih le
    have mass : μ.real (neighbours W x)=kernelAlpha μ W := (independent_le_alpha μ stable).antisymm (by
      change degree μ W x≤∫ y,h y ∂μ at lower;rwa [deg,cap] at lower)
    exact ⟨⟨stable,mass⟩,(integral_eq_iff_of_ae_le iw ih le).mp (by change degree μ W x=∫ y,h y ∂μ;rw [cap,mass];exact deg)⟩
  exact ⟨facts.mono (fun _ h=>h.1),(Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun wm sm)).mpr (facts.mono (fun _ h=>h.2))⟩
end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.independence_degree_saturation
