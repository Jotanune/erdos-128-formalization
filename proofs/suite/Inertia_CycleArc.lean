import Inertia_PathForest
import Mathlib.Logic.Equiv.Fin.Basic
open Finset R3Spectral
namespace SparseHalfSuite.PentagonGluing
open PentagonForest Deletion
noncomputable section

def cyclicAdj {n : ℕ} [NeZero n] (i j : Fin n) : Prop := i+1=j ∨ j+1=i

theorem step_values {n : ℕ} [NeZero n] (big : 1<n) (i j : Fin n) (step : i+1=j) :
    i.val+1=j.val ∨ (i.val+1=n ∧ j.val=0) := by
  have one : ((1 : Fin n):ℕ)=1 := by rw [Fin.val_one',Nat.mod_eq_of_lt big]
  have e := congrArg Fin.val step
  change (i.val+((1 : Fin n):ℕ))%n=j.val at e;rw [one] at e
  by_cases h : i.val+1<n
  · rw [Nat.mod_eq_of_lt h] at e;exact Or.inl e
  · have eq : i.val+1=n := by omega
    rw [eq,Nat.mod_self] at e;exact Or.inr ⟨eq,e.symm⟩

theorem rotate_adj {n : ℕ} [NeZero n] (r i j : Fin n) :
    cyclicAdj (r+i) (r+j) ↔ cyclicAdj i j := by simp [cyclicAdj,add_assoc]

variable {n k : ℕ} [NeZero (n+k)]

def leftSite (r : Fin (n+k)) (i : Fin n) := r+Fin.castAdd k i
def rightSite (r : Fin (n+k)) (j : Fin k) := r+Fin.natAdd n j

theorem left_path (np : 0<n) (kp : 0<k) (r : Fin (n+k)) (i j : Fin n)
    (adj : cyclicAdj (leftSite r i) (leftSite r j)) : i.val+1=j.val ∨ j.val+1=i.val := by
  rcases (rotate_adj _ _ _).mp adj with e|e
  · have h := step_values (by omega) _ _ e;change i.val+1=j.val ∨ i.val+1=n+k ∧ j.val=0 at h;omega
  · have h := step_values (by omega) _ _ e;change j.val+1=i.val ∨ j.val+1=n+k ∧ i.val=0 at h;omega

theorem right_path (np : 0<n) (kp : 0<k) (r : Fin (n+k)) (i j : Fin k)
    (adj : cyclicAdj (rightSite r i) (rightSite r j)) : i.val+1=j.val ∨ j.val+1=i.val := by
  rcases (rotate_adj _ _ _).mp adj with e|e
  · have h := step_values (by omega) _ _ e;change n+i.val+1=n+j.val ∨ n+i.val+1=n+k ∧ n+j.val=0 at h;omega
  · have h := step_values (by omega) _ _ e;change n+j.val+1=n+i.val ∨ n+j.val+1=n+k ∧ n+i.val=0 at h;omega

theorem arc_boundary (np : 0<n) (kp : 0<k) (r : Fin (n+k)) (i : Fin n) (j : Fin k)
    (adj : cyclicAdj (leftSite r i) (rightSite r j)) :
    (i.val+1=n ∧ j.val=0) ∨ (i.val=0 ∧ j.val+1=k) := by
  rcases (rotate_adj _ _ _).mp adj with e|e
  · have h := step_values (by omega) _ _ e;change i.val+1=n+j.val ∨ i.val+1=n+k ∧ n+j.val=0 at h;omega
  · have h := step_values (by omega) _ _ e;change n+j.val+1=i.val ∨ n+j.val+1=n+k ∧ i.val=0 at h;omega

def arcIndex (r : Fin (n+k)) : Fin n ⊕ Fin k ≃ Fin (n+k) :=
  finSumFinEquiv.trans (Equiv.addLeft r)

theorem arc_coords (r : Fin (n+k)) :
    (∀ i,arcIndex r (.inl i)=leftSite r i) ∧ (∀ j,arcIndex r (.inr j)=rightSite r j) :=
  ⟨fun _=>rfl,fun _=>rfl⟩
end
end SparseHalfSuite.PentagonGluing
#print axioms SparseHalfSuite.PentagonGluing.step_values
#print axioms SparseHalfSuite.PentagonGluing.rotate_adj
#print axioms SparseHalfSuite.PentagonGluing.left_path
#print axioms SparseHalfSuite.PentagonGluing.right_path
#print axioms SparseHalfSuite.PentagonGluing.arc_boundary
#print axioms SparseHalfSuite.PentagonGluing.arc_coords

