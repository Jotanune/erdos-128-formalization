import Rigidity_KernelDefectLimits
import Rigidity_KernelQuotientBounds

open MeasureTheory Set Filter Topology
namespace SparseHalfSuite.Graphon
noncomputable section

def defectWindow (K : Set (ℝ×ℝ)) (b : ℝ) : Prop := ∀ ε : ℝ,0<ε → ∃ η : ℝ,0<η ∧
  ∀ (W : ℝ×ℝ→ℝ), AdmissibleKernel W → ∀ p∈K,
    degreeVariance W p.1+codegreeVariance W p.1 p.2<η → kernelBeta levelMeasure W<b+ε

theorem compact_defect_window (compactness : KernelCutCompactness) (counting : StarBookCounting)
    {K : Set (ℝ×ℝ)} (compact : IsCompact K) {b : ℝ}
    (exactFibre : ∀ (W : ℝ×ℝ→ℝ), AdmissibleKernel W → ∀ p∈K,
      degreeVariance W p.1=0 → codegreeVariance W p.1 p.2=0 → kernelBeta levelMeasure W≤b) :
    defectWindow K b := by
  intro ε pos
  by_contra! no
  have data (n : ℕ) := no (1/((n:ℝ)+1)) (by positivity)
  choose U hu q member small bad using data
  obtain ⟨v,hv,σ,incσ,plim⟩ := compact.tendsto_subseq member
  obtain ⟨φ,inc,W,hw,e,δ,lim,aligned⟩ := compactness (fun n=>U (σ n)) (fun n=>hu (σ n))
  let j n := σ (φ n)
  have ij : StrictMono j := incσ.comp inc
  obtain ⟨cost,stars,books⟩ := cut_moment_limits counting (fun n=>U (j n)) (fun n=>hu (j n)) hw e lim aligned
  obtain ⟨dl,cl⟩ := defect_limits _ (fun n=>hu (j n)) hw _ (plim.comp inc.tendsto_atTop) stars books
  have tiny : Tendsto (fun n=>1/((j n:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp ij.tendsto_atTop
  have bound := le_of_tendsto_of_tendsto (dl.add cl) tiny (Eventually.of_forall fun n=>(small (j n)).le)
  obtain ⟨dn,cn⟩ := variances_nonnegative hw v.1 v.2
  have zero := exactFibre W hw v hv (by linarith) (by linarith)
  have costly := le_of_tendsto_of_tendsto tendsto_const_nhds cost (Eventually.of_forall fun n=>bad (j n))
  linarith

theorem small_defect_window (compactness : KernelCutCompactness) (counting : StarBookCounting)
    (published : FiniteStronglyRegularBound) {K : Set (ℝ×ℝ)} (compact : IsCompact K)
    (region : ∀ p∈K,0<p.2 ∧ p.2<p.1 ∧ p.1<1/2) : defectWindow K (1/50) := by
  apply compact_defect_window compactness counting compact
  intro W hw p member deg code
  obtain ⟨c0,cD,D1⟩ := region p member
  obtain ⟨Q⟩ := zero_defect_quotient levelMeasure hw.meas hw.range hw.sym c0 cD D1 deg code hw.triangle
  exact uniform_quotient_bound Q c0 cD published

theorem small_clebsch_defect (compactness : KernelCutCompactness) (counting : StarBookCounting) :
    ∃ η : ℝ,0<η ∧ ∀ (W : ℝ×ℝ→ℝ), AdmissibleKernel W →
     degreeVariance W (5/16)+codegreeVariance W (5/16) (1/8)<η → kernelBeta levelMeasure W<1/50 := by
  let p : ℝ×ℝ := (5/16,1/8)
  have win : defectWindow {p} (1/64) := by
    apply compact_defect_window compactness counting isCompact_singleton
    intro W hw q hq deg code
    obtain rfl : q=p := Set.mem_singleton_iff.mp hq
    obtain ⟨Q⟩ := zero_defect_quotient levelMeasure hw.meas hw.range hw.sym (c:=(1/8)) (D:=(5/16))
      (by norm_num) (by norm_num) (by norm_num) deg code hw.triangle
    exact (clebsch_quotient_minimum Q).le
  obtain ⟨η,pos,bill⟩ := win (1/50-1/64) (by norm_num)
  exact ⟨η,pos,fun W h small=>by simpa only [add_sub_cancel] using bill W h p (mem_singleton p) small⟩

end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.compact_defect_window
#print axioms SparseHalfSuite.Graphon.small_defect_window
#print axioms SparseHalfSuite.Graphon.small_clebsch_defect
