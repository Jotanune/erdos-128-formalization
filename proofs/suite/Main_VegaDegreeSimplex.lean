import Main_VegaDegreeInteger

open Finset R3Spectral
namespace SparseHalfSuite.VegaDegree
open Cuts

/-- Barycentric reconstruction from a degree floor. The identities involving
the two matrices can be checked on the finite template, independently of w. -/
theorem degree_simplex {I : Type} [Fintype I] [DecidableEq I]
    (a raw coeff : M I) (omega w : V I) (hw : capacities w) {s c : ℝ} (sp : 0 < s)
    (weights : ∀ i, 0 ≤ omega i) (fit : ∀ i, c ≤ row a w i)
    (facets : ∀ t j, coeff t j = (omega t/s)*(a t j-c))
    (total : ∀ j, ∑ t, coeff t j = 1)
    (inverse : ∀ i j, ∑ t, (coeff t j * raw t i) = if i=j then 1 else 0) :
    ∃ θ : V I, capacities θ ∧ ∀ i, average θ (fun t => raw t i) = w i := by
  let θ t := row coeff w t
  have formula t : θ t = (omega t/s)*(row a w t-c) := by
    have e j : coeff t j*w j = (omega t/s)*(a t j*w j) - ((omega t/s)*c)*w j := by
      rw [facets]
      ring
    change (∑ j, coeff t j*w j) = _
    simp_rw [e, sum_sub_distrib, ← mul_sum, hw.2, mul_one]
    unfold row
    ring
  refine ⟨θ, ⟨fun i => (formula i).symm ▸ mul_nonneg (div_nonneg (weights i) sp.le) (sub_nonneg.mpr (fit i)), ?_⟩, ?_⟩
  · change (∑ t, ∑ j, coeff t j*w j) = 1
    rw [sum_comm]
    simp only [← sum_mul, total, one_mul, hw.2]
  · intro i
    change (∑ t, (∑ j, coeff t j*w j)*raw t i) = w i
    simp_rw [sum_mul]
    rw [sum_comm]
    have eq (j t) : (coeff t j*w j)*raw t i = (coeff t j*raw t i)*w j := by ring
    simp_rw [eq, ← sum_mul, inverse]
    simp

end SparseHalfSuite.VegaDegree
#print axioms SparseHalfSuite.VegaDegree.degree_simplex
