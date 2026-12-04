import Rigidity_KernelDefects

open MeasureTheory Set Filter
namespace SparseHalfSuite.Graphon
noncomputable section
variable {X : Type} [MeasurableSpace X]

/-- At each step a fresh leaf is integrated independently. -/
def rootedStar (μ : Measure X) (W : X×X→ℝ) (x : X) : ℕ→ℝ
  | 0 => 1
  | n+1 => ∫ z,W (x,z)*rootedStar μ W x n ∂μ

/-- Two fixed roots and a fresh common neighbour at each step. -/
def rootedBook (μ : Measure X) (W : X×X→ℝ) (p : X×X) : ℕ→ℝ
  | 0 => 1
  | n+1 => ∫ z,(W (p.1,z)*W (p.2,z))*rootedBook μ W p n ∂μ

def starDensity (μ : Measure X) (W : X×X→ℝ) (n : ℕ) :=
  ∫ x,rootedStar μ W x n ∂μ
def bookDensity (μ : Measure X) (W : X×X→ℝ) (join : Bool) (n : ℕ) :=
  ∫ p,(if join then W p else 1)*rootedBook μ W p n ∂(μ.prod μ)

theorem star_power (μ : Measure X) (W : X×X→ℝ) (x : X) (n : ℕ) :
    rootedStar μ W x n=(degree μ W x)^n := by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [rootedStar,ih,integral_mul_const,pow_succ];exact mul_comm ..

theorem book_power (μ : Measure X) (W : X×X→ℝ) (p : X×X) (n : ℕ) :
    rootedBook μ W p n=(commonDegree μ W p)^n := by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [rootedBook,ih,integral_mul_const,pow_succ];exact mul_comm ..

theorem degree_defect_stars (μ : Measure X) [IsProbabilityMeasure μ] {W : X×X→ℝ}
    (hm : Measurable W) (hw : ∀ p,W p∈Icc 0 1) (D : ℝ) :
    (∫ x,(degree μ W x-D)^2 ∂μ)=starDensity μ W 2 - (2*D)*starDensity μ W 1 + D^2 := by
  let d := degree μ W
  have b x : d x∈Icc 0 1 := by simpa [d] using degree_range μ hm hw x
  have di := bounded_integrable μ (measurable_degree μ hm) b
  have sq := bounded_integrable μ ((measurable_degree μ hm).pow_const 2) (fun x=>
    show d x^2∈Icc 0 (1:ℝ) from ⟨sq_nonneg _,by nlinarith [(b x).1,(b x).2,mul_nonneg (b x).1 (sub_nonneg.mpr (b x).2)]⟩)
  have lin : Integrable (fun x=>2*D*d x) μ := di.const_mul _
  have sub : Integrable (fun x=>d x^2-2*D*d x) μ := sq.sub lin
  calc
    _ = ∫ x,(d x^2-2*D*d x)+D^2 ∂μ := by apply integral_congr_ae;apply Eventually.of_forall;intro x;dsimp [d];ring
    _ = _ := by
      rw [integral_add sub (integrable_const _),integral_sub sq lin,integral_const_mul]
      simp [starDensity,star_power,d]

end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.star_power
#print axioms SparseHalfSuite.Graphon.book_power
#print axioms SparseHalfSuite.Graphon.degree_defect_stars
