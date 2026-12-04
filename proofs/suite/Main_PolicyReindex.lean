import Main_PolicyAcceptedFull
open SpectralReplay Finset R3Spectral
namespace SparseHalfSuite.ReplayBounds
noncomputable section

def resizeV {n m : ℕ} (size : n=m) (x : V (Fin n)) (i : Fin m) := x (Fin.cast size.symm i)
def resizeM {n m : ℕ} (size : n=m) (H : M (Fin n)) (i j : Fin m) := H (Fin.cast size.symm i) (Fin.cast size.symm j)

theorem resize_vector {n m : ℕ} (size : n=m) {v : Vec} {x : V (Fin n)} (ok : VecTruth v x) :
    VecTruth v (resizeV size x) := by subst m;exact ok

theorem resize_matrix {n m : ℕ} (size : n=m) {A : Mat} {H : M (Fin n)} (ok : MatTruth A H) :
    MatTruth A (resizeM size H) := by subst m;exact ok

theorem static_gate {g : Graph} {s : State} {m : ℕ} {p : Proposal} {out : Vec×Bool}
    (flat : flatActive g s=false) (more : s.active.size≠2) (accepted : direction g s m p=some out) :
    2≤s.active.size ∧ (branchData g s m p).pass p=true ∧ out=((branchData g s m p).output,false) := by
  obtain ⟨minimum,_,_,cases'⟩:=accepted_direction g s m p out accepted
  rcases cases' with h|h|h
  · rw [flat] at h;simp at h
  · exact False.elim (more h.2.1)
  · exact ⟨minimum,h.2.2⟩
end
end SparseHalfSuite.ReplayBounds
#print axioms SparseHalfSuite.ReplayBounds.resize_vector
#print axioms SparseHalfSuite.ReplayBounds.resize_matrix
#print axioms SparseHalfSuite.ReplayBounds.static_gate

