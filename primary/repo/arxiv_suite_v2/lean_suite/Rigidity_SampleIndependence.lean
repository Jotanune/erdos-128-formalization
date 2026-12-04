import Rigidity_WindowCompletion
import Rigidity_PatternStep
open MeasureTheory Set Finset Filter Topology R3Spectral
namespace SparseHalfSuite.Graphon
open Minimum PathStructure DegreeReduction
noncomputable section

theorem label_mass (μ : Measure ℝ) [IsProbabilityMeasure μ] {I : Type} [Fintype I] [MeasurableSpace I]
    [MeasurableSingletonClass I] (p : ℝ→I) (mp : Measurable p) (S : Finset I) :
    μ.real (p ⁻¹' (S : Set I))=value (partMass μ p) S := by
  classical
  let f (i : I):ℝ:=if i∈S then 1 else 0
  have sm : MeasurableSet (p ⁻¹' (S : Set I)):=mp S.finite_toSet.measurableSet
  have expr (x : ℝ) : (p ⁻¹' (S : Set I)).indicator (fun _=>(1:ℝ)) x=f (p x) := by
    by_cases h : p x∈S <;> simp [Set.indicator,f,h]
  have pay:=finite_label_integral μ p (fun i=>mp (measurableSet_singleton i)) f
  simp_rw [←expr] at pay
  rw [integral_indicator_const _ sm,smul_eq_mul,mul_one] at pay
  simpa [f,value,ite_mul,←sum_filter] using pay

theorem label_probability (g : WindowGraph) (p : ℝ→g.Sites) (mp : Measurable p) : capacities (partMass levelMeasure p) := by
  refine ⟨fun _=>measureReal_nonneg,?_⟩
  have h:=label_mass levelMeasure p mp univ
  simpa [value] using h.symm

theorem label_independence (g : WindowGraph) (p : ℝ→g.Sites) (mp : Measurable p)
    (S : Finset g.Sites) (ind : Independent g.rel S) : value (partMass levelMeasure p) S≤kernelAlpha levelMeasure (g.step p) := by
  rw [←label_mass levelMeasure p mp S]
  refine independent_le_alpha levelMeasure ⟨mp S.finite_toSet.measurableSet,Eventually.of_forall ?_⟩
  intro z l r
  change matrixOf g.rel (p z.1) (p z.2)=0
  simp [matrixOf,ind _ l _ r]

theorem sample_alpha_radius {W : ℝ×ℝ→ℝ} (adm : AdmissibleKernel W) {a : ℝ} (gap : kernelAlpha levelMeasure W<a) :
    ∃ δ : ℝ,0<δ ∧ ∀ (g : WindowGraph) (p : ℝ→g.Sites),Measurable p →
      rectBound levelMeasure (fun t=>W t-g.step p t) δ →
      ∀ S : Finset g.Sites,Independent g.rel S → value (partMass levelMeasure p) S≤a := by
  by_contra! h
  let err (n : ℕ):ℝ:=1/((n:ℝ)+1)
  have ep n : 0<err n:=by dsimp [err];positivity
  choose g p mp cut S ind large using fun n=>h (err n) (ep n)
  have upper:=alpha_cut_upper levelMeasure adm.meas adm.range (fun n=>(g n).step (p n))
    (fun n=>(g n).step_meas (mp n)) (δ:=err) (z:=fun _=>a) tendsto_one_div_add_atTop_nhds_zero_nat cut tendsto_const_nhds
    (fun n=>(large n).le.trans (label_independence (g n) (p n) (mp n) (S n) (ind n)))
  exact gap.not_ge upper
end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.label_mass
#print axioms SparseHalfSuite.Graphon.label_probability
#print axioms SparseHalfSuite.Graphon.label_independence
#print axioms SparseHalfSuite.Graphon.sample_alpha_radius
