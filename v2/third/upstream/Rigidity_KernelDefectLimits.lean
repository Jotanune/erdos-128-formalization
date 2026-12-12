import Rigidity_KernelMomentLimits

open MeasureTheory Set Filter Topology
namespace SparseHalfSuite.Graphon
noncomputable section

def degreeVariance (W : ℝ×ℝ→ℝ) (D : ℝ) := ∫ x,(degree levelMeasure W x-D)^2 ∂levelMeasure
def codegreeVariance (W : ℝ×ℝ→ℝ) (D c : ℝ) :=
  ∫ p,codegreeError levelMeasure W c D p ∂(levelMeasure.prod levelMeasure)

theorem variances_nonnegative {W : ℝ×ℝ→ℝ} (hw : AdmissibleKernel W) (D c : ℝ) :
    0≤degreeVariance W D ∧ 0≤codegreeVariance W D c :=
  ⟨integral_nonneg (fun _=>sq_nonneg _),integral_nonneg (fun p=>mul_nonneg
    (mul_nonneg (sub_nonneg.mpr (hw.range p).2) (sq_nonneg _)) (sq_nonneg _))⟩

theorem defect_limits (U : ℕ→ℝ×ℝ→ℝ) (hu : ∀ n,AdmissibleKernel (U n))
    {W : ℝ×ℝ→ℝ} (hw : AdmissibleKernel W) (q : ℕ→ℝ×ℝ) {v : ℝ×ℝ}
    (params : Tendsto q atTop (𝓝 v))
    (stars : ∀ k,Tendsto (fun n=>starDensity levelMeasure (U n) k) atTop (𝓝 (starDensity levelMeasure W k)))
    (books : ∀ b k,Tendsto (fun n=>bookDensity levelMeasure (U n) b k) atTop (𝓝 (bookDensity levelMeasure W b k))) :
    Tendsto (fun n=>degreeVariance (U n) (q n).1) atTop (𝓝 (degreeVariance W v.1)) ∧
    Tendsto (fun n=>codegreeVariance (U n) (q n).1 (q n).2) atTop (𝓝 (codegreeVariance W v.1 v.2)) := by
  have first : Tendsto (fun n=>(q n).1) atTop (𝓝 v.1) := continuous_fst.continuousAt.tendsto.comp params
  constructor
  · simp only [degreeVariance,degree_defect_stars levelMeasure hw.meas hw.range,
      fun n=>degree_defect_stars levelMeasure (hu n).meas (hu n).range]
    exact ((stars 2).sub ((first.const_mul 2).mul (stars 1))).add (first.pow 2)
  · simp only [codegreeVariance,codegree_defect_books levelMeasure hw.meas hw.range,
      fun n=>codegree_defect_books levelMeasure (hu n).meas (hu n).range]
    apply tendsto_finset_sum
    intro i _
    have coeff : Continuous (fun p : ℝ×ℝ=>bookCoef p.2 p.1 i) := by
      fin_cases i <;> simp [bookCoef] <;> fun_prop
    exact (coeff.continuousAt.tendsto.comp params).mul ((books false i).sub (books true i))

end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.variances_nonnegative
#print axioms SparseHalfSuite.Graphon.defect_limits
