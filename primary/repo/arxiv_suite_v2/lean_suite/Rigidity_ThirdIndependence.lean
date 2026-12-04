import Rigidity_ThirdPruning
import Rigidity_KernelAttainment
open MeasureTheory Set Filter Topology
namespace SparseHalfSuite.Graphon
noncomputable section
variable {X : Type} [MeasurableSpace X]

theorem third_alpha_estimate (μ : Measure X) [IsProbabilityMeasure μ] {U W : X×X→ℝ}
    (um : Measurable U) (ub : ∀ p,U p∈Icc 0 1) (wm : Measurable W) (wb : ∀ p,W p∈Icc 0 1)
    (triangle : ∫ p,triangleTerm U p ∂((μ.prod μ).prod μ)=0) {e δ : ℝ} (e0 : 0≤e)
    (floor : ∀ᵐ x ∂μ,1/3-e≤degree μ U x) (alpha : kernelAlpha μ U≤1/3+e)
    (cut : rectBound μ (fun p=>U p-W p) δ) :
    kernelAlpha μ W≤1/3+(3*e+Real.sqrt (e^2+8*δ))/2 ∧
    kernelAlpha μ W≤1/3+2*e+Real.sqrt (2*δ) := by
  obtain ⟨S,ind,hS⟩ := independence_attained μ wm
  let x := μ.real S.val-1/3
  have δ0 : 0≤δ := (abs_nonneg _).trans (cut univ univ MeasurableSet.univ MeasurableSet.univ)
  have disc : 0≤e^2+8*δ := by positivity
  have sq := Real.sq_sqrt disc
  have sq' := Real.sq_sqrt (show 0≤2*δ by positivity)
  have v0 := Real.sqrt_nonneg (e^2+8*δ)
  have u0 := Real.sqrt_nonneg (2*δ)
  have ve : e≤Real.sqrt (e^2+8*δ) := (Real.le_sqrt e0 disc).mpr (by nlinarith only [δ0])
  have bound : x≤(3*e+Real.sqrt (e^2+8*δ))/2 := by
    by_cases small : x≤2*e
    · linarith
    have a := prune_square μ um ub triangle floor alpha S.val S.property (le_of_not_ge small)
    have b := independent_square_price μ um ub wm wb cut ind
    change (x/2-e)*(x-e)≤_ at a
    by_contra! h
    have pos := mul_pos (show 0<2*x-3*e-Real.sqrt (e^2+8*δ) by linarith)
      (show 0<2*x-3*e+Real.sqrt (e^2+8*δ) by linarith)
    nlinarith only [pos,sq,a.trans b]
  have radical : Real.sqrt (e^2+8*δ)≤e+2*Real.sqrt (2*δ) := by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨by linarith,by nlinarith only [sq',mul_nonneg e0 u0]⟩
  rw [←hS];dsimp [x] at bound
  constructor <;> linarith

theorem third_alpha_limit (μ : Measure X) [IsProbabilityMeasure μ] {U : ℕ→X×X→ℝ} {W : X×X→ℝ}
    (um : ∀ n,Measurable (U n)) (ub : ∀ n p,U n p∈Icc 0 1) (wm : Measurable W) (wb : ∀ p,W p∈Icc 0 1)
    (triangle : ∀ n,∫ p,triangleTerm (U n) p ∂((μ.prod μ).prod μ)=0)
    (e δ : ℕ→ℝ) (e0 : ∀ n,0≤e n) (en : Tendsto e atTop (𝓝 0)) (dn : Tendsto δ atTop (𝓝 0))
    (floor : ∀ n,∀ᵐ x ∂μ,1/3-e n≤degree μ (U n) x) (alpha : ∀ n,kernelAlpha μ (U n)≤1/3+e n)
    (cut : ∀ n,rectBound μ (fun p=>U n p-W p) (δ n)) : kernelAlpha μ W≤1/3 := by
  have lim : Tendsto (fun n=>1/3+2*e n+Real.sqrt (2*δ n)) atTop (𝓝 (1/3:ℝ)) := by
    have two : Tendsto (fun _ : ℕ=>(2:ℝ)) atTop (𝓝 2) := tendsto_const_nhds
    have third : Tendsto (fun _ : ℕ=>(1/3:ℝ)) atTop (𝓝 (1/3)) := tendsto_const_nhds
    simpa only [Function.comp_def,mul_zero,add_zero,Real.sqrt_zero] using
      (third.add (two.mul en)).add (Real.continuous_sqrt.continuousAt.tendsto.comp (two.mul dn))
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds lim (fun n=>
    (third_alpha_estimate μ (um n) (ub n) wm wb (triangle n) (e0 n) (floor n) (alpha n) (cut n)).2)
end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.third_alpha_estimate
#print axioms SparseHalfSuite.Graphon.third_alpha_limit
