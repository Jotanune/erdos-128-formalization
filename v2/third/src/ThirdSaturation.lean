import Rigidity_ChvatalInduced

open Finset R3Spectral
namespace SparseHalfSuite.Graphon.Third
open Minimum PathStructure DegreeReduction
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J]

/-- At the endpoint one needs only a degree floor. Repetitions in a list
are retained in the sum. A strictly positive law promotes both equalities
from averages to pointwise identities. -/
theorem saturated_list {E : I → I → Prop} [DecidableRel E]
    (w : V I) (law : capacities w) (positive : ∀ i, 0 < w i)
    (low : ∀ i, 1/3 ≤ row (matrixOf E) w i)
    {m : ℕ} (size : Fintype.card J = 3*m) (t : J → I)
    (cap : ∀ i, (univ.filter (fun j => E (t j) i)).card ≤ m) :
    (∀ i, (univ.filter (fun j => E (t j) i)).card = m) ∧
    ∀ j, row (matrixOf E) w (t j) = 1/3 := by
  let c (i : I) := (univ.filter (fun j => E (t j) i)).card
  have count i : (c i : ℝ) = ∑ j, matrixOf E (t j) i := by
    unfold c
    rw [card_filter]
    push_cast
    rfl
  have balance : (∑ i, w i * ((m:ℝ) - c i)) +
      (∑ j, (row (matrixOf E) w (t j) - 1/3)) = 0 := by
    have exchange : (∑ i, w i * (c i : ℝ)) = ∑ j, row (matrixOf E) w (t j) := by
      simp_rw [count, mul_sum]
      rw [Finset.sum_comm]
      simp only [row,mul_comm]
    simp_rw [mul_sub]
    rw [sum_sub_distrib, sum_sub_distrib, ←sum_mul, law.2, exchange]
    simp [size]
    ring
  have h₁ i : 0 ≤ w i * ((m:ℝ) - c i) :=
    mul_nonneg (law.1 i) (sub_nonneg.mpr (by exact_mod_cast cap i))
  have h₂ j : 0 ≤ row (matrixOf E) w (t j) - 1/3 := sub_nonneg.mpr (low _)
  obtain ⟨e₁,e₂⟩ := (add_eq_zero_iff_of_nonneg
      (sum_nonneg (s:=univ) (fun i _ => h₁ i))
      (sum_nonneg (s:=univ) (fun j _ => h₂ j))).mp balance
  constructor
  · intro i
    have e := (sum_eq_zero_iff_of_nonneg (fun i _ => h₁ i)).mp e₁ i (mem_univ i)
    have h := (mul_eq_zero.mp e).resolve_left (positive i).ne'
    exact_mod_cast (sub_eq_zero.mp h).symm
  · intro j
    exact sub_eq_zero.mp ((sum_eq_zero_iff_of_nonneg (fun j _ => h₂ j)).mp e₂ j (mem_univ j))

/-- The hypothesis of exact regularity on all vertices can be dropped
from the Chvátal witness theorem. -/
theorem chvatal_min_degree [DecidableEq I] {E : I → I → Prop} [DecidableRel E]
    (sy : Symmetric E) (tf : TriangleFree E) (t : Fin 12 → I)
    (lab : ∀ i j, j ∈ ChvatalModel.near i ↔ E (t i) (t j))
    (w : V I) (law : capacities w) (positive : ∀ i, 0 < w i)
    (low : ∀ i, 1/3 ≤ row (matrixOf E) w i) :
    beta (matrixOf E) w ≤ 23/1152 := by
  apply ChvatalModel.Supports.occurrence_bound sy tf t lab _ w law positive low
  refine (saturated_list (E:=E) w law positive low (by decide : Fintype.card (Fin 12) = 3*4) t ?_).1
  intro x
  apply ChvatalModel.Supports.independent_card
  intro i hi
  apply Finset.disjoint_left.mpr
  intro j hj nj
  exact tf (t i) (t j) x ((lab i j).mp nj) (mem_filter.mp hj).2 (sy (mem_filter.mp hi).2)
end
end SparseHalfSuite.Graphon.Third
#print axioms SparseHalfSuite.Graphon.Third.saturated_list
#print axioms SparseHalfSuite.Graphon.Third.chvatal_min_degree
