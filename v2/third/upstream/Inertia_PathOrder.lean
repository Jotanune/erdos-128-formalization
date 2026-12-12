import Inertia_ForestChoice
open Finset R3Spectral
namespace SparseHalfSuite.PentagonForest

noncomputable section

def towards {n : ℕ} (r i : Fin n) : Fin n :=
  if _h : i.val<r.val then ⟨i.val+1,by omega⟩
  else if _k : r.val < i.val then ⟨i.val-1,by omega⟩ else i

def pathRoot {n : ℕ} (r : Fin n) : Rooting (Fin n) where
  parent := towards r
  root := fun _=>r
  depth := fun i=>i.val-r.val+(r.val-i.val)
  root_id := fun _=>rfl
  component := fun _=>rfl
  stationary := by
    intro i
    by_cases h : i.val<r.val
    · simp only [towards,dif_pos h];constructor
      · intro e;have := congrArg Fin.val e;dsimp at this;omega
      · intro e;subst i;omega
    · by_cases k : r.val < i.val
      · simp only [towards,dif_neg h,dif_pos k];constructor
        · intro e;have := congrArg Fin.val e;dsimp at this;omega
        · intro e;subst i;omega
      · have e : r=i := Fin.ext (by omega);simp [towards,h,k,e]
  earlier := by
    intro i e
    by_cases h : i.val < r.val <;> by_cases k : r.val < i.val <;> simp [towards,h,k] at e ⊢ <;> omega

theorem path_parent {n : ℕ} (r i j : Fin n) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
    (pathRoot r).parent i=j ∨ (pathRoot r).parent j=i := by
  have forward (s t : Fin n) (step : s.val+1=t.val) : towards r s=t ∨ towards r t=s := by
    by_cases before : s.val < r.val
    · left;apply Fin.ext;simp only [towards,dif_pos before];exact step
    · have after : r.val < t.val := by omega
      have no : ¬t.val < r.val := by omega
      right;apply Fin.ext;simp only [towards,dif_neg no,dif_pos after];omega
  exact adj.elim (forward i j) (fun h=>(forward j i h).symm)

end
end SparseHalfSuite.PentagonForest
#print axioms SparseHalfSuite.PentagonForest.path_parent
