import Inertia_IndependentGlue

open Finset R3Spectral
namespace SparseHalfSuite.VegaDegree
open Cuts PentagonGluing

variable {I P : Type} [Fintype I] [Fintype P]

/-- Every convex mixture of the certified weights has a feasible physical half.
Both indices of the polar inequality vary independently. -/
theorem physical_polar_mixture (A : M I) (symmetry : symm A)
    (θ : V P) (probability : capacities θ) (weights profiles : P → V I)
    (physical : ∀ a, profiles a ∈ halves (weights a)) {bound : ℝ}
    (polars : ∀ a b, form A (profiles a) (profiles b) / 2 ≤ bound) :
    ∃ f ∈ halves (fun i => average θ (fun a => weights a i)), energy A f ≤ bound := by
  classical
  let f i := average θ (fun a => profiles a i)
  refine ⟨f, ⟨?_, ?_⟩, ?_⟩
  · intro i
    exact ⟨sum_nonneg (fun a _ => mul_nonneg (probability.1 a) ((physical a).1 i).1),
      sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left ((physical a).1 i).2 (probability.1 a))⟩
  · change (∑ i, average θ (fun a => profiles a i)) = 1/2
    rw [← avg_sum]
    simp only [fun a => (physical a).2]
    exact avg_constant θ probability (1/2)
  · have charges := average_cap (productLaw θ θ) (product_probability probability probability)
        (fun z : P × P => form A (profiles z.1) (profiles z.2)) (2*bound)
        (fun z _ => by linarith only [polars z.1 z.2])
    rw [independent_cross θ θ A symmetry profiles profiles] at charges
    change form A f f / 2 ≤ bound
    exact (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr (by simpa [f,mul_comm] using charges)

/-- The positive regularizing vectors in the Vega classification rule out
the degree threshold on every larger template, with its own weight matrix. -/
theorem larger_template_excluded (A : M I) (symmetry : symm A) (w Ω : V I)
    (law : capacities w) (positive : ∀ i, 0 ≤ Ω i) {k : ℝ} (large : 19 ≤ k)
    (regular : ∀ i, row A Ω i = k) (total : ∑ i, Ω i = 3*k-1) :
    ¬ (∀ i, (13:ℝ)/38 ≤ row A w i) := by
  classical
  intro degrees
  have polar : form A Ω w = k := by
    rw [form_symm symmetry Ω w]
    simp only [form, regular, ← sum_mul, law.2, one_mul]
  have estimate := sum_le_sum (s:=univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (degrees i) (positive i))
  change (∑ i, Ω i * (13/38)) ≤ form A Ω w at estimate
  rw [← sum_mul, total, polar] at estimate
  linarith

end SparseHalfSuite.VegaDegree

#print axioms SparseHalfSuite.VegaDegree.physical_polar_mixture
#print axioms SparseHalfSuite.VegaDegree.larger_template_excluded
