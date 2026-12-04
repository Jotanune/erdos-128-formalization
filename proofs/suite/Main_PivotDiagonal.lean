import Main_PivotForm
open Finset R3Spectral
namespace SparseHalfSuite.ReplayBounds
noncomputable section

def diagonals : (n : ℕ)→ℕ→(ℕ→ℕ→ℝ)→V (Fin n)
  | 0,_,_=>Fin.elim0
  | t+1,j,A=>Fin.cons (A j j) (diagonals t (j+1) (lowerUpdate A j))

theorem diagonal_list (n j : ℕ) (A : ℕ→ℕ→ℝ) :
    List.ofFn (diagonals n j A)=realPivots n j A := by
  induction n generalizing j A with
  | zero=>rfl
  | succ n ih=>rw [List.ofFn_succ];simp [diagonals,realPivots,ih]

theorem symmetric_update (A : ℕ→ℕ→ℝ) (sy : ∀ i j,A i j=A j i) (j r s : ℕ) :
    lowerUpdate A j r s=lowerUpdate A j s r := by
  unfold lowerUpdate;rw [sy r s,sy r j,sy s j];ring

/-- All changes of variables are invertible, so the signs of the accepted interval
pivots determine the inertia of the represented real quadratic form. -/
theorem diagonalize (n j : ℕ) (A : ℕ→ℕ→ℝ) (sy : ∀ r s,A r s=A s r)
    (nz : ∀ v∈realPivots n j A,v≠0) :
    ∃ e : V (Fin n)≃ₗ[ℝ]V (Fin n), ∀ x,squareForm (localMatrix n j A) x=
      ∑ i,diagonals n j A i*(e x i)^2 := by
  induction n generalizing j A with
  | zero=>
    refine ⟨LinearEquiv.refl _ _,fun _=>?_⟩;simp [squareForm]
  | succ n ih=>
    let K := localMatrix (n+1) j A
    have d0 : K 0 0≠0 := by
      change A (j+0) (j+0)≠0;simpa only [Nat.add_zero] using nz (A j j) (by simp [realPivots])
    have sym : symm K := fun r s=>sy _ _
    obtain ⟨e,price⟩ := ih (j+1) (lowerUpdate A j) (symmetric_update A sy j) (fun v h=>nz v (List.mem_cons_of_mem _ h))
    refine ⟨shear K e,fun x=>?_⟩
    rw [quadratic_step K sym d0,show update K=localMatrix n (j+1) (lowerUpdate A j) from next_matrix n j A,price,Fin.sum_univ_succ]
    change K 0 0*(x 0+(shearPrice K) (Fin.tail x))^2+_=
      A j j*(x 0+(shearPrice K) (Fin.tail x))^2+_
    simp only [K,localMatrix,Fin.val_zero,Nat.add_zero,diagonals,shear,LinearEquiv.coe_mk,LinearEquiv.coe_toLinearMap,Fin.cons_succ];rfl

end
end SparseHalfSuite.ReplayBounds
#print axioms SparseHalfSuite.ReplayBounds.diagonal_list
#print axioms SparseHalfSuite.ReplayBounds.symmetric_update
#print axioms SparseHalfSuite.ReplayBounds.diagonalize

