import Main_CubicPartitions
import Mathlib.Data.Fintype.Perm

open Finset
namespace SparseHalfSuite.CubicLaw

section
variable {S : Type} [Fintype S] [DecidableEq S]

/-- Relabel the two ends of each pair by the same permutation. -/
def relabelPartner (τ σ : Equiv.Perm S) (i : S) : S := σ (τ (σ.symm i))

omit [Fintype S] [DecidableEq S] in
theorem relabelPartner_ne (τ σ : Equiv.Perm S) (free : ∀ a, τ a ≠ a) (i : S) :
    relabelPartner τ σ i ≠ i := by
  intro bad
  exact free (σ.symm i) (σ.injective (bad.trans (σ.apply_symm_apply i).symm))

omit [Fintype S] in
private theorem swap_partner (τ σ : Equiv.Perm S) {i j k : S} (ij : i ≠ j) (ik : i ≠ k) :
    relabelPartner τ (σ.trans (Equiv.swap j k)) i = Equiv.swap j k (relabelPartner τ σ i) := by
  have fixed : Equiv.swap j k i = i := Equiv.swap_apply_of_ne_of_ne ij ik
  simp [relabelPartner, fixed]

/-- For a fixed label i the counts of permutations pairing it to j and k agree.
Swapping j and k after the original relabelling is the explicit bijection. -/
theorem equal_partner_fibres (τ : Equiv.Perm S) (i j k : S) (ij : i ≠ j) (ik : i ≠ k) :
    Fintype.card {σ : Equiv.Perm S // relabelPartner τ σ i = j} =
    Fintype.card {σ : Equiv.Perm S // relabelPartner τ σ i = k} := by
  classical
  let e : {σ : Equiv.Perm S // relabelPartner τ σ i = j} ≃
          {σ : Equiv.Perm S // relabelPartner τ σ i = k} := {
    toFun := fun s => ⟨s.1.trans (Equiv.swap j k), by
      rw [swap_partner τ s.1 ij ik, s.2, Equiv.swap_apply_left]⟩
    invFun := fun s => ⟨s.1.trans (Equiv.swap j k), by
      rw [swap_partner τ s.1 ij ik, s.2, Equiv.swap_apply_right]⟩
    left_inv := fun s => by apply Subtype.ext; ext a; simp
    right_inv := fun s => by apply Subtype.ext; ext a; simp
  }
  exact Fintype.card_congr e

end
end SparseHalfSuite.CubicLaw
#print axioms SparseHalfSuite.CubicLaw.relabelPartner_ne
#print axioms SparseHalfSuite.CubicLaw.equal_partner_fibres
#print axioms SparseHalfSuite.CubicLaw.swap_partner
