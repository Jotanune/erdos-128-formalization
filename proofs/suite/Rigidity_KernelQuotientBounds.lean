import Rigidity_KernelQuotient
import Rigidity_ClebschDefects

open MeasureTheory Set R3Spectral
namespace SparseHalfSuite.Graphon
noncomputable section
variable {X : Type} [MeasurableSpace X]

/-- The published finite strongly regular theorem, for uniform vertex weights. -/
def FiniteStronglyRegularBound : Prop := ∀ (I : Type) [Fintype I] (A : M I),
  symm A → (∀ i,A i i=0) → (∀ i j,A i j=0 ∨ A i j=1) →
  (∀ i j k,A i j*A j k*A k i=0) → ∀ d c : ℝ, 0<d → 0<c →
  (∀ i,(∑ j,A i j)=d) → (∀ i j,i≠j → A i j=0 → (∑ k,A i k*A j k)=c) →
  beta A (Regular.uniform I) ≤ 1/50

theorem uniform_quotient_bound {μ : Measure X} {W : X×X→ℝ} {D c : ℝ}
    (Q : UniformKernelQuotient μ W D c) (c0 : 0<c) (cD : c<D)
    (published : FiniteStronglyRegularBound) : kernelBeta μ W≤1/50 := by
  classical
  let m := (D^2-c*(1-D))/(D-c)
  have size : (Fintype.card Q.sites:ℝ)*m=1 := by
    have := Q.normalized.2
    simpa [Q.mass,Finset.sum_const,nsmul_eq_mul,m] using this
  have npos : (0:ℝ)<Fintype.card Q.sites := by
    have nn : (0:ℝ)≤Fintype.card Q.sites := by positivity
    by_contra ng
    rw [le_antisymm (not_lt.mp ng) nn] at size
    norm_num at size
  have mpos : 0<m := pos_of_mul_pos_right (show 0<(Fintype.card Q.sites:ℝ)*m from size ▸ zero_lt_one) npos.le
  have uniform : partMass μ Q.label=Regular.uniform Q.sites := by
    funext i;rw [Q.mass];change m=1/(Fintype.card Q.sites:ℝ)
    exact (eq_div_iff npos.ne').mpr (by linarith only [size, mul_comm (Fintype.card Q.sites:ℝ) m])
  rw [Q.minimum,uniform]
  apply published Q.sites Q.adj Q.symmetric Q.diagonal Q.binary Q.triangle (D/m) (c/m)
    (div_pos (c0.trans cD) mpos) (div_pos c0 mpos)
  · intro i
    apply (eq_div_iff mpos.ne').mpr
    have calcRow := Q.regular i
    simpa [row,Q.mass,m,Finset.sum_mul] using calcRow
  · intro i j ne miss
    apply (eq_div_iff mpos.ne').mpr
    have calcRow := Q.nonedge i j ne miss
    rw [Finset.sum_mul]
    simpa [Twins.codeg,Q.mass,m,mul_comm,mul_left_comm,mul_assoc] using calcRow

theorem clebsch_quotient_minimum {μ : Measure X} {W : X×X→ℝ}
    (Q : UniformKernelQuotient μ W (5/16) (1/8)) : kernelBeta μ W=1/64 := by
  classical
  letI : Fintype (Twins.Class Q.adj) := Fintype.ofFinite _
  have reg : Twins.degreeDefect Q.adj (partMass μ Q.label) (5/16)=0 := by
    simp [Twins.degreeDefect,Q.regular]
  have code : Twins.pairDefect Q.adj (partMass μ Q.label) (5/16) (1/8)=0 := by
    apply Finset.sum_eq_zero;intro i _
    apply Finset.sum_eq_zero;intro j _
    by_cases same : i=j
    · subst j
      have h : Twins.codeg Q.adj (partMass μ Q.label) i i=5/16 := by
        refine Eq.trans ?_ (Q.regular i)
        apply Finset.sum_congr rfl;intro k _
        rcases Q.binary i k with v|v <;> simp [v]
      simp [h]
    · rcases Q.binary i j with z|o
      · simp [Q.nonedge i j same z]
      · simp [o]
  exact Q.minimum.trans (Twins.finite_clebsch Q.symmetric Q.diagonal Q.binary Q.triangle
    Q.normalized Q.positive reg code).2

end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.uniform_quotient_bound
#print axioms SparseHalfSuite.Graphon.clebsch_quotient_minimum
