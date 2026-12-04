import RootedIID
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.NormNum

namespace HybridFiniteLift
open scoped BigOperators
abbrev Positions := Fin 8

noncomputable def orbit8 (f : TFGraph Positions → ℝ) (H : TFGraph Positions) : ℝ :=
  (∑ p : Equiv.Perm Positions, f (induced H p)) / 40320

theorem relabel_orbit (f : TFGraph Positions → ℝ) (H : TFGraph Positions)
    (p : Equiv.Perm Positions) : orbit8 f (induced H p) = orbit8 f H := by
  unfold orbit8
  congr 1
  exact Equiv.sum_comp (Equiv.mulLeft p) (fun q : Equiv.Perm Positions => f (induced H q))

theorem expectation_orbit {V : Type*} [Fintype V] (w : V → ℝ)
    (G : TFGraph V) (f : TFGraph Positions → ℝ) :
    expectation Positions w (fun x => orbit8 f (induced G x)) =
    expectation Positions w (fun x => f (induced G x)) := by
  classical
  have hh (p : Equiv.Perm Positions) :
      ∑ x, sampleWeight w x * f (induced (induced G x) p) =
      ∑ x, sampleWeight w x * f (induced G x) :=
    iid_exchange w p (fun x => f (induced G x))
  have card : Fintype.card (Equiv.Perm Positions) = 40320 := by
    rw [Fintype.card_perm, Fintype.card_fin]; decide
  unfold expectation orbit8
  simp only [div_eq_mul_inv, ← mul_assoc, Finset.mul_sum]
  rw [← Finset.sum_mul, Finset.sum_comm]
  simp only [hh, Finset.sum_const, Finset.card_univ, card, nsmul_eq_mul]
  ring

/-- The selected entry is realized by a vertex-position permutation. -/
structure CatalogueWitness (rep : Fin 410 → TFGraph Positions) (H : TFGraph Positions) where
  index : Fin 410
  perm : Equiv.Perm Positions
  realizes : H = induced (rep index) perm

/-- Transport the iid scalar to the typed host ledger, using explicit catalogue witnesses. -/
theorem classified_orbit {V : Type*} [Fintype V] (w : V → ℝ)
    (G : TFGraph V) (rep : Fin 410 → TFGraph Positions)
    (witness : ∀ H, CatalogueWitness rep H) (f : TFGraph Positions → ℝ) :
    expectation Positions w (fun x => f (induced G x)) =
    ∑ h : Fin 410, typeMass (sampleWeight w)
       (fun x : Positions → V => (witness (induced G x)).index) h * orbit8 f (rep h) := by
  rw [realization_by_type, ← expectation_orbit w G f]
  unfold expectation
  apply Finset.sum_congr rfl
  intro x _
  congr 1
  exact (congrArg (orbit8 f) (witness (induced G x)).realizes).trans (relabel_orbit _ _ _)

end HybridFiniteLift
#print axioms HybridFiniteLift.relabel_orbit
#print axioms HybridFiniteLift.expectation_orbit
#print axioms HybridFiniteLift.classified_orbit

