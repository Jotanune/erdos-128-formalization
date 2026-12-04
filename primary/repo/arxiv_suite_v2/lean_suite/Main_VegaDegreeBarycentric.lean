import Main_VegaDegreeSimplex

open Finset R3Spectral
namespace SparseHalfSuite.VegaDegree
open Cuts
variable {n : ℕ}

def facetNumerator (a : Fin n → Fin n → ℕ) (omega : Fin n → ℕ) (t j : Fin n) : ℤ :=
  (omega t:ℤ)*(38*(a t j:ℤ)-13)

abbrev SimplexTable (a : Fin n → Fin n → ℕ) (omega : Fin n → ℕ)
    (raw : Fin n → Fin n → ℤ) (k scale : ℕ) : Prop :=
  0<k ∧ 0<scale ∧ (∀ j, ∑ t, facetNumerator a omega t j = (k:ℤ)) ∧
  ∀ i j, ∑ t, (facetNumerator a omega t j * raw t i) = if i=j then (k:ℤ)*scale else 0

/-- Each column is a signed affine certificate. The degree floor makes its
barycentric coefficient nonnegative for the actual input law. -/
theorem simplex_from_integers {a : Fin n → Fin n → ℕ} {omega : Fin n → ℕ}
    {raw : Fin n → Fin n → ℤ} {k scale : ℕ} (check : SimplexTable a omega raw k scale)
    (w : V (Fin n)) (prob : capacities w) (degree : ∀ i, (13:ℝ)/38 ≤ row (fun i j => (a i j:ℝ)) w i) :
    ∃ θ : V (Fin n), capacities θ ∧ ∀ i, average θ (fun t => (raw t i:ℝ)/scale) = w i := by
  obtain ⟨kp,sp,col,matrix⟩:=check
  have K : 0<(k:ℝ) := by exact_mod_cast kp
  have S : 0<(scale:ℝ) := by exact_mod_cast sp
  apply degree_simplex (fun i j => (a i j:ℝ)) (fun t i => (raw t i:ℝ)/scale)
      (fun t j => (facetNumerator a omega t j:ℝ)/k) (fun i => (omega i:ℝ)) w prob
      (s := (k:ℝ)/38) (by positivity) (fun _ => Nat.cast_nonneg _) degree
  · intro t j
    unfold facetNumerator
    push_cast
    field_simp [K.ne']
    ring
  · intro j
    simp_rw [div_eq_mul_inv, ← sum_mul, ← Int.cast_sum, col]
    simp [K.ne']
  · intro i j
    have ij : ((∑ t, facetNumerator a omega t j * raw t i : ℤ):ℝ) =
        if i=j then (k:ℝ)*scale else 0 := by
      rw [matrix]; split <;> push_cast <;> rfl
    simp_rw [div_mul_div_comm, div_eq_mul_inv, ← sum_mul, ← Int.cast_mul, ← Int.cast_sum, ij]
    split <;> field_simp [K.ne',S.ne']

end SparseHalfSuite.VegaDegree
#print axioms SparseHalfSuite.VegaDegree.simplex_from_integers
