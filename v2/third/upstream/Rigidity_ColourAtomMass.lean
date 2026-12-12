import Rigidity_ColourAtomDegrees
open MeasureTheory Set Filter
namespace SparseHalfSuite.Graphon
noncomputable section
variable {X : Type} [MeasurableSpace X]

theorem rectangle_bill_constant (μ : Measure X) [IsFiniteMeasure μ] {W : X×X→ℝ}
    (wm : Measurable W) (wb : ∀ p,W p∈Icc 0 1) {S T : Set X} (sm : MeasurableSet S) {v : ℝ}
    (row : ∀ᵐ x ∂μ,x∈S → degree (μ.restrict T) W x=v) :
    rectangleBill μ W S T=μ.real S*v := by
  rw [rectangle_rows μ wm wb]
  have eq : degree (μ.restrict T) W=ᵐ[μ.restrict S] fun _=>v := (ae_restrict_iff' sm).mpr row
  rw [integral_congr_ae eq,integral_const,smul_eq_mul,measureReal_restrict_apply_univ]

/-- At every atom of the common outgoing-degree law each vertex sees
exactly half the mass in either adjacent colour of its own level. -/
theorem tied_colour_half_mass (μ : Measure X) [IsProbabilityMeasure μ] {W : X×X→ℝ}
    (wm : Measurable W) (wb : ∀ p,W p∈Icc 0 1) (sy : ∀ᵐ p ∂(μ.prod μ),W p=W p.swap)
    (tr : ∫ p,triangleTerm W p ∂((μ.prod μ).prod μ)=0) (c : X→Fin 3)
    (col : ∀ i,stableSet μ W (block c i)) (alpha : kernelAlpha μ W=1/3)
    (reg : ∀ᵐ x ∂μ,degree μ W x=1/3) (t : ℝ) :
    let S := colourSlice μ W c
    let a := μ.real (S 0 {t})
    0<a → t=μ.real (S 0 (Iio t))+a/2 ∧ ∀ i,∀ᵐ x ∂μ,x∈S i {t} →
      degree (μ.restrict (S (i+1) {t})) W x=a/2 ∧ degree (μ.restrict (S (i+2) {t})) W x=a/2 := by
  intro S a ap
  let l := μ.real (S 0 (Iio t))
  let h := μ.real (S 0 (Ioi t))
  have mc j := (col j).1
  have sm j {B : Set ℝ} (m : MeasurableSet B) := measurable_colourSlice μ wm c mc j m
  have atom (i : Fin 3) : μ.real (S i {t})=a := equal_colour_slices μ wm wb sy tr c col alpha reg i 0 _ (measurableSet_singleton t)
  obtain ⟨parts,ds,de⟩ := colour_partition μ W c 0 t
  have mass := three_colour_masses μ c col alpha 0
  rw [←parts,measureReal_union de (sm 0 measurableSet_Ioi),measureReal_union ds (sm 0 (measurableSet_singleton t))] at mass
  change l+a+h=1/3 at mass
  have row i := tied_colour_degrees μ wm wb sy tr c col alpha reg i t
  have out : rectangleBill μ W (S 0 {t}) (S 1 {t})=a*(t-l) := by
    rw [←atom 0]
    exact rectangle_bill_constant μ wm wb (sm 0 (measurableSet_singleton t))
      ((row 0).mono fun _ v inside=>(v inside).1)
  have incoming : rectangleBill μ W (S 1 {t}) (S 0 {t})=a*(1/3-t-h) := by
    rw [←atom 1]
    exact rectangle_bill_constant μ wm wb (sm 1 (measurableSet_singleton t))
      ((row 1).mono fun _ v inside=>(v inside).2)
  have eq : a*(t-l)=a*(1/3-t-h) := out.symm.trans ((rectangle_reverse μ sy _ _).trans incoming)
  have same := mul_left_cancel₀ ap.ne' eq
  have om : t-l=a/2 := by linarith only [mass,same]
  have im : 1/3-t-h=a/2 := by linarith only [same,om]
  refine ⟨by linarith only [om],?_⟩
  intro i
  exact (row i).mono fun _ v inside=>⟨(v inside).1.trans om,(v inside).2.trans im⟩
end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.rectangle_bill_constant
#print axioms SparseHalfSuite.Graphon.tied_colour_half_mass
