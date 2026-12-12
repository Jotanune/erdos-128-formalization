import Rigidity_ThirdColourLimit
open MeasureTheory Set Filter Topology Finset
namespace SparseHalfSuite.Graphon
noncomputable section
variable {X J : Type} [MeasurableSpace X] [Fintype J]

def multiplicity (B : J→Set X) (x : X) : ℝ := ∑ j,(B j).indicator (fun _=>1) x

theorem multiplicity_test (μ : Measure X) [IsFiniteMeasure μ] (B : J→Set X) (bm : ∀ j,MeasurableSet (B j))
    (S : Set X) (ms : MeasurableSet S) :
    (∫ x in S,multiplicity B x ∂μ)=∑ j,(μ.restrict (B j)).real S := by
  unfold multiplicity;rw [integral_finset_sum _ (fun j _=>(integrable_const (1:ℝ)).indicator (bm j))]
  apply sum_congr rfl;intro j _
  rw [integral_indicator_const _ (bm j),smul_eq_mul,mul_one,measureReal_restrict_apply (bm j),measureReal_restrict_apply ms,inter_comm]

/-- Test the limiting multiplicity first on its excess set, then on the whole
space. Equality of total mass removes the remaining slack. -/
theorem multiplicity_exact (μ : Measure X) [IsProbabilityMeasure μ] (B : J→Set X)
    (bm : ∀ j,MeasurableSet (B j)) {m : ℝ} (total : (∑ j,μ.real (B j))=m)
    (cap : ∀ S,MeasurableSet S → (∑ j,(μ.restrict (B j)).real S)≤μ.real S*m) :
    ∀ᵐ x ∂μ,multiplicity B x=m := by
  let f := multiplicity B
  have int : Integrable f μ := integrable_finset_sum _ (fun j _=>(integrable_const (1:ℝ)).indicator (bm j))
  have meas : Measurable f := Finset.measurable_sum _ (fun j _=>measurable_const.indicator (bm j))
  let S := {x | m<f x}
  have ms : MeasurableSet S := measurableSet_lt measurable_const meas
  have charge : (∫ x in S,f x ∂μ)≤∫ _ in S,m ∂μ := by rw [multiplicity_test μ B bm S ms,setIntegral_const,smul_eq_mul];exact cap S ms
  have bounded : ∀ᵐ x ∂μ,f x≤m := by
    have pos : ∀ᵐ x ∂μ.restrict S,0≤f x-m := (ae_restrict_mem ms).mono (fun x hx=>sub_nonneg.mpr (le_of_lt (show m<f x from hx)))
    have eq : ∫ x in S,f x-m ∂μ=0 := by
      apply le_antisymm _ (integral_nonneg_of_ae pos)
      rw [integral_sub int.integrableOn (integrable_const _)];linarith only [charge]
    have vanish := (integral_eq_zero_iff_of_nonneg_ae pos (int.integrableOn.sub (integrable_const _))).mp eq
    change ∀ᵐ x ∂μ.restrict S,f x-m=0 at vanish
    rw [ae_restrict_iff' ms] at vanish
    filter_upwards [vanish] with x hx
    by_contra! excess
    exact (sub_ne_zero.mpr excess.ne') (hx excess)
  have pay : (∫ x,f x ∂μ)=m := by
    have h := multiplicity_test μ B bm univ MeasurableSet.univ
    simpa only [setIntegral_univ,measureReal_restrict_apply_univ,total] using h
  have eq : (∫ x,m-f x ∂μ)=0 := by rw [integral_sub (integrable_const _) int,integral_const,pay];simp
  have zero := (integral_eq_zero_iff_of_nonneg_ae (bounded.mono fun _ h=>sub_nonneg.mpr h) ((integrable_const _).sub int)).mp eq
  exact zero.mono fun _ h=>(sub_eq_zero.mp h).symm

theorem finite_cover_limit (μ : Measure X) [IsProbabilityMeasure μ] {W : X×X→ℝ}
    (wm : Measurable W) (wb : ∀ p,W p∈Set.Icc 0 1) (K : ℕ→X×X→ℝ) (D : ℕ→J→Set X)
    (stable : ∀ n j,stableSet μ (K n) (D n j)) (δ : ℕ→ℝ) (dz : Tendsto δ atTop (𝓝 0))
    (near : ∀ n,rectBound μ (fun p=>W p-K n p) (δ n))
    (totals : ∀ j,Tendsto (fun n=>μ.real (D n j)) atTop (𝓝 (kernelAlpha μ W)))
    {m : ℝ} (total : (Fintype.card J:ℝ)*kernelAlpha μ W=m) (cap : ∀ n,∀ᵐ x ∂μ,multiplicity (D n) x≤m) :
    ∃ B : J→MeasSet X,(∀ j,stableSet μ W (B j).val ∧ μ.real (B j).val=kernelAlpha μ W) ∧
          ∀ᵐ x ∂μ,multiplicity (fun j=>(B j).val) x=m := by
  let U := Ultrafilter.of (atTop : Filter ℕ)
  choose B st size limits using fun j=>saturated_independent_limit μ wm wb K (fun n=>D n j)
    (fun n=>stable n j) δ dz near (totals j) U (Ultrafilter.of_le atTop)
  refine ⟨B,fun j=>⟨st j,size j⟩,multiplicity_exact μ _ (fun j=>(B j).property) (by simp [size,total]) ?_⟩
  intro S ms
  apply le_of_tendsto_of_tendsto (tendsto_finset_sum univ (fun j _=>limits j S ms)) tendsto_const_nhds
  apply Eventually.of_forall;intro n
  change (∑ j,(μ.restrict (D n j)).real S)≤μ.real S*m
  rw [←multiplicity_test μ (D n) (fun j=>(stable n j).1) S ms]
  have pay := integral_mono_ae (integrable_finset_sum univ (fun j _=>(integrable_const (1:ℝ)).indicator (stable n j).1))
    (integrable_const m) (ae_restrict_of_ae (s:=S) (cap n))
  simpa only [setIntegral_const,smul_eq_mul] using pay
end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.multiplicity_test
#print axioms SparseHalfSuite.Graphon.multiplicity_exact
#print axioms SparseHalfSuite.Graphon.finite_cover_limit
