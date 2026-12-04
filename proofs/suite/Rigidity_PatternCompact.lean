import Rigidity_ThirdCompact
import Rigidity_PatternPartition
open MeasureTheory Set Filter Topology
namespace SparseHalfSuite.Graphon
noncomputable section

/-- All marked sets are extracted along the same compact subsequence as the
kernel. Saturation is relative to the limit of the completed graphs. -/
theorem marked_third_limit {J : Type} [Fintype J] (compactness : KernelCutCompactness)
    (counting : StarBookCounting) {m : ℕ} (size : Fintype.card J=3*m) {b : ℝ}
    (sequence : ∀ η : ℝ,0<η → ∃ U : ℝ×ℝ→ℝ, AdmissibleKernel U ∧
        (∀ᵐ x ∂levelMeasure,1/3-η≤degree levelMeasure U x) ∧
        kernelAlpha levelMeasure U≤1/3+η ∧ b<kernelBeta levelMeasure U ∧
        ∃ D : J→Set ℝ, (∀ j,stableSet levelMeasure U (D j)) ∧
        (∀ j,1/3-η≤levelMeasure.real (D j)) ∧ (∀ᵐ x ∂levelMeasure,multiplicity D x≤(m:ℝ))) :
    ∃ W : ℝ×ℝ→ℝ,AdmissibleKernel W ∧ (∀ᵐ x ∂levelMeasure,degree levelMeasure W x=1/3) ∧
      kernelAlpha levelMeasure W=1/3 ∧ b≤kernelBeta levelMeasure W ∧
      ∃ B : J→MeasSet ℝ,(∀ j,stableSet levelMeasure W (B j).val ∧ levelMeasure.real (B j).val=1/3) ∧
        ∀ᵐ x ∂levelMeasure,multiplicity (fun j=>(B j).val) x=(m:ℝ) := by
  let η (n : ℕ) := 1/((n:ℝ)+1)
  have ep n : 0<η n := by dsimp [η];positivity
  choose U hu low high bad D ind masses multi using fun n=>sequence (η n) (ep n)
  obtain ⟨φ,increase,W,hw,e,δ,dist,near⟩ := compactness U hu
  let V n := relabelKernel (e n) (U (φ n))
  have hv n : AdmissibleKernel (V n) := relabel_admissible (e n) (near n).1 (hu (φ n))
  have transformed n (x : ℝ) : degree levelMeasure (V n) x=degree levelMeasure (U (φ n)) (e n x) :=
    (near n).1.integral_comp' (fun y=>U (φ n) (e n x,y))
  have floors n : ∀ᵐ x ∂levelMeasure,1/3-η (φ n)≤degree levelMeasure (V n) x := by
    filter_upwards [(near n).1.quasiMeasurePreserving.ae (low (φ n))] with x hx
    rw [transformed];exact hx
  have alphas n : kernelAlpha levelMeasure (V n)≤1/3+η (φ n) :=
    (relabel_alpha levelMeasure (e n) (near n).1 (hu (φ n)).meas).trans_le (high (φ n))
  have reverse n : rectBound levelMeasure (fun p=>V n p-W p) (δ n) := by
    intro S T hs ht
    have old := (near n).2 S T hs ht
    have neg : (fun p=>V n p-W p)=(fun p=>-(W p-V n p)) := by funext p;ring
    change |∫ p in S ×ˢ T,(fun p=>V n p-W p) p ∂(levelMeasure.prod levelMeasure)|≤_
    rw [neg];simpa only [integral_neg,abs_neg] using old
  have limit : Tendsto (fun n=>η (φ n)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.comp increase.tendsto_atTop
  have cap := third_alpha_limit levelMeasure (fun n=>(hv n).meas) (fun n=>(hv n).range) hw.meas hw.range
    (fun n=>(hv n).triangle) (fun n=>η (φ n)) δ (fun n=>(ep _).le) limit dist floors alphas reverse
  obtain ⟨cost,stars,_⟩ := cut_moment_limits counting (fun n=>U (φ n)) (fun n=>hu (φ n)) hw e dist near
  have regular := third_regular_limit (fun n=>U (φ n)) (fun n=>hu (φ n)) hw _ limit (fun n=>low (φ n)) (fun n=>high (φ n)) stars
  have witness := (regular.and (degree_below_independence levelMeasure hw.meas hw.range hw.triangle)).exists
  obtain ⟨x,hx,ax⟩ := witness
  have alpha := cap.antisymm (hx ▸ ax)
  let A (n : ℕ) (j : J) := e n ⁻¹' D (φ n) j
  have stable n j : stableSet levelMeasure (V n) (A n j) :=
    relabel_stable levelMeasure (e n) (near n).1 (ind (φ n) j)
  have measure n j : levelMeasure.real (A n j)=levelMeasure.real (D (φ n) j) :=
    congrArg ENNReal.toReal ((near n).1.measure_preimage (ind (φ n) j).1.nullMeasurableSet)
  have totals j : Tendsto (fun n=>levelMeasure.real (A n j)) atTop (𝓝 (kernelAlpha levelMeasure W)) := by
    rw [alpha]
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le (g:=fun n=>1/3-η (φ n)) (h:=fun n=>1/3+η (φ n))
      (by simpa using (tendsto_const_nhds (x:=(1/3:ℝ)) (f:=atTop)).sub limit)
      (by simpa using (tendsto_const_nhds (x:=(1/3:ℝ)) (f:=atTop)).add limit)
    · intro n;change 1/3-η (φ n)≤levelMeasure.real (A n j);rw [measure];exact masses (φ n) j
    · intro n;exact (independent_le_alpha levelMeasure (stable n j)).trans (alphas n)
  have count : (Fintype.card J:ℝ)*kernelAlpha levelMeasure W=(m:ℝ) := by
    rw [alpha,size];push_cast;ring
  have marked n : ∀ᵐ x ∂levelMeasure,multiplicity (A n) x≤(m:ℝ) := by
    filter_upwards [(near n).1.quasiMeasurePreserving.ae (multi (φ n))] with x h
    exact h
  obtain ⟨B,hB,hcov⟩:=finite_cover_limit levelMeasure hw.meas hw.range V A stable δ dist
    (fun n=>(near n).2) totals count marked
  exact ⟨W,hw,regular,alpha,le_of_tendsto_of_tendsto' tendsto_const_nhds cost (fun n=>(bad (φ n)).le),
    B,fun j=>⟨(hB j).1,(hB j).2.trans alpha⟩,hcov⟩
end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.marked_third_limit
