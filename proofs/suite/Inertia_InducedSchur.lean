import Inertia_ContactRows
open Finset R3Spectral
namespace SparseHalfSuite.Schur
noncomputable section
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- A right inverse of a symmetric square matrix is symmetric. -/
theorem inverse_symmetric (B T : M I) (sy : symm B)
    (inv : ∀ i j,product B T i j=if i=j then 1 else 0) : symm T := by
  let U (i j : I) := T j i
  have left (i j : I) : product U B i j=(if i=j then 1 else 0) := by
    have eq : product U B i j=product B T j i := by
      unfold product U
      exact sum_congr rfl (fun p _=>by rw [sy p j,mul_comm])
    rw [eq,inv];simp [eq_comm]
  have two := associate U B T
  intro i j
  have h := congrFun (congrFun two i) j
  change (∑ p,U i p*product B T p j)=(∑ p,product U B i p*T p j) at h
  simpa [U,inv,left,mul_ite,ite_mul] using h.symm

/-- Elimination on a base embedded in the full adjacency. The bound on negative
subspaces is imposed on the graph itself. The base can have arbitrary order. -/
theorem induced_schur (A : M J) (tf : R4Sphere.TF A) (φ : I→J) (T : M I)
    (inv : ∀ i j,product (fun a b=>A (φ a) (φ b)) T i j=if i=j then 1 else 0)
    (H : V (Fin 3)→ₗ[ℝ]V I)
    (neg : ∀ x,x≠0 → form (fun a b=>A (φ a) (φ b)) (H x) (H x)<0)
    (index : IndexAtMost 3 (fun x=>form A x x)) :
    (∀ i,(∀ p,A (φ p) i=0) → ∀ t,A t i=0) ∧
    (∀ i j,(∀ p,A (φ p) i=A (φ p) j) → (∃ p,A (φ p) i=1) → ∀ t,A t i=A t j) ∧
    (∀ i p,(∀ a,A (φ a) i=A (φ a) (φ p)) → ∀ t,A t i=A t (φ p)) := by
  classical
  let B (i j : I) := A (φ i) (φ j)
  let R (p : I) (j : J) := A (φ p) j
  have bs : symm B := fun i j=>tf.symmetry (φ i) (φ j)
  have ps : PSD (fun i j=>A i j-correction R (product T R) i j) := by
    apply schur_positive 3 B bs _ _ _ _ H neg (embedded_index A tf.symmetry φ (id:J→J) 3 index)
    intro i j
    change product B (product T R) i j=R i j
    rw [associate]
    change (∑ p,product B T i p*R p j)=_
    change ∀ i j,product B T i j=_ at inv
    simp [inv,ite_mul]
  obtain ⟨zero,twins⟩ := rows_of_residual A tf φ T (inverse_symmetric B T bs inv) ps
  refine ⟨zero,twins,?_⟩
  intro i p matchCol
  apply twins _ _ matchCol
  by_contra! no
  have missing (a : I) : A (φ a) (φ p)=0 := (tf.entries _ _).resolve_right (fun e=>no a ((matchCol a).trans e))
  have eq := inv p p
  change (∑ a,A (φ p) (φ a)*T a p)=(if p=p then 1 else 0) at eq
  have rowZero (a : I) := (tf.symmetry (φ p) (φ a)).trans (missing a)
  simp [rowZero] at eq
end
end SparseHalfSuite.Schur
#print axioms SparseHalfSuite.Schur.inverse_symmetric
#print axioms SparseHalfSuite.Schur.induced_schur
