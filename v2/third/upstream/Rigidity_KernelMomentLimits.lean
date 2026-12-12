import Rigidity_KernelRelabel
import Rigidity_WindowPresentation

open MeasureTheory Set Filter Topology
namespace SparseHalfSuite.Graphon
noncomputable section

/-- Cut compactness on the triangle-free locus, modulo measure-preserving changes of variable. -/
def KernelCutCompactness : Prop := ∀ U : ℕ→ℝ×ℝ→ℝ, (∀ n,AdmissibleKernel (U n)) →
    ∃ (φ : ℕ→ℕ), StrictMono φ ∧ ∃ (W : ℝ×ℝ→ℝ), AdmissibleKernel W ∧
    ∃ (e : ℕ→ℝ ≃ᵐ ℝ) (δ : ℕ→ℝ), Tendsto δ atTop (𝓝 0) ∧
    ∀ n,MeasurePreserving (e n) levelMeasure levelMeasure ∧
      rectBound levelMeasure (fun p=>W p-relabelKernel (e n) (U (φ n)) p) (δ n)

/-- The simple-graph counting lemma restricted to stars and two-root books.
The optional root edge is counted once. -/
def StarBookCounting : Prop := ∀ (U W : ℝ×ℝ→ℝ), Measurable U → Measurable W →
    (∀ p,U p∈Icc 0 1) → (∀ p,W p∈Icc 0 1) → ∀ δ : ℝ,
    rectBound levelMeasure (fun p=>W p-U p) δ → ∀ n : ℕ,
    |starDensity levelMeasure W n-starDensity levelMeasure U n|≤n*δ ∧
    ∀ b : Bool, |bookDensity levelMeasure W b n-bookDensity levelMeasure U b n|
      ≤(2*(n:ℝ)+(if b then 1 else 0))*δ

theorem squeeze_discrepancy {u δ : ℕ→ℝ} {a L : ℝ} (lim : Tendsto δ atTop (𝓝 0))
    (bounds : ∀ n, |a-u n|≤L*δ n) : Tendsto u atTop (𝓝 a) := by
  have vanish : Tendsto (fun n=>L*δ n) atTop (𝓝 0) := by simpa using lim.const_mul L
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le
    (g:=fun n=>a-L*δ n) (h:=fun n=>a+L*δ n)
  · simpa using (tendsto_const_nhds (x:=a)).sub vanish
  · simpa using (tendsto_const_nhds (x:=a)).add vanish
  · intro n;linarith [(abs_le.mp (bounds n)).2]
  · intro n;linarith [(abs_le.mp (bounds n)).1]

theorem cut_moment_limits (counting : StarBookCounting) (U : ℕ→ℝ×ℝ→ℝ)
    (hu : ∀ n,AdmissibleKernel (U n)) {W : ℝ×ℝ→ℝ} (hw : AdmissibleKernel W)
    (e : ℕ→ℝ ≃ᵐ ℝ) {δ : ℕ→ℝ} (lim : Tendsto δ atTop (𝓝 0))
    (compare : ∀ n,MeasurePreserving (e n) levelMeasure levelMeasure ∧
      rectBound levelMeasure (fun p=>W p-relabelKernel (e n) (U n) p) (δ n)) :
    Tendsto (fun n=>kernelBeta levelMeasure (U n)) atTop (𝓝 (kernelBeta levelMeasure W)) ∧
    (∀ k,Tendsto (fun n=>starDensity levelMeasure (U n) k) atTop (𝓝 (starDensity levelMeasure W k))) ∧
    ∀ b k,Tendsto (fun n=>bookDensity levelMeasure (U n) b k) atTop (𝓝 (bookDensity levelMeasure W b k)) := by
  let V n := relabelKernel (e n) (U n)
  have mv n : Measurable (V n) := (hu n).meas.comp ((e n).prodCongr (e n)).measurable
  have bv n p : V n p∈Icc 0 1 := (hu n).range _
  have bill n k := counting (V n) W (mv n) hw.meas (bv n) hw.range (δ n) (compare n).2 k
  refine ⟨squeeze_discrepancy (L:=1/2) lim ?_,fun k=>squeeze_discrepancy (L:=k) lim ?_,
    fun b k=>squeeze_discrepancy (L:=2*(k:ℝ)+(if b then 1 else 0)) lim ?_⟩
  · intro n
    have test := beta_cut_bound levelMeasure (mv n) hw.meas (bv n) hw.range (compare n).2
    rw [← relabel_minimum levelMeasure (e n) (compare n).1 (U n)]
    linarith
  · intro n
    simpa only [V,(relabel_moments levelMeasure (e n) (compare n).1 (U n) k false).1] using (bill n k).1
  · intro n
    simpa only [V,(relabel_moments levelMeasure (e n) (compare n).1 (U n) k b).2] using (bill n k).2 b

end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.squeeze_discrepancy
#print axioms SparseHalfSuite.Graphon.cut_moment_limits
