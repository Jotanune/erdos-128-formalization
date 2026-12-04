import Inertia_ArcBudget
open Finset R3Spectral
namespace SparseHalfSuite.PentagonGluing
noncomputable section
variable {n k : ℕ} [NeZero (n+k)]

theorem ends (np : 0<n) (kp : 0<k) (r : Fin (n+k)) :
    leftSite r (firstOf np)=r ∧ leftSite r (lastOf np)+1=rightSite r (firstOf kp) ∧
    rightSite r (lastOf kp)+1=r := by
  have one : ((1 : Fin (n+k)):ℕ)=1 := by rw [Fin.val_one',Nat.mod_eq_of_lt (by omega)]
  have first : Fin.castAdd k (firstOf np)=(0:Fin (n+k)) := Fin.ext rfl
  have last : Fin.castAdd k (lastOf np)+1=Fin.natAdd n (firstOf kp) := by
    apply Fin.ext;change ((n-1)+((1:Fin (n+k)):ℕ))%(n+k)=n+0
    rw [one,Nat.mod_eq_of_lt (by omega)];omega
  have tail : Fin.natAdd n (lastOf kp)+1=(0:Fin (n+k)) := by
    apply Fin.ext;change (n+(k-1)+((1:Fin (n+k)):ℕ))%(n+k)=0
    rw [one,show n+(k-1)+1=n+k by omega,Nat.mod_self]
  simp only [leftSite,rightSite,first,add_zero,add_assoc,last,tail,and_self]

theorem total_arcs (p : V (Fin (n+k))) (hp : capacities p) (r : Fin (n+k)) :
    (∑ i,p (leftSite r i))+(∑ j,p (rightSite r j))=1 := by
  have mass := Equiv.sum_comp (arcIndex (n:=n) (k:=k) r) p
  rw [Fintype.sum_sum_type,hp.2] at mass;exact mass

theorem single_budget {k : ℕ} [NeZero (1+k)] (kp : 0<k) (p : V (Fin (1+k))) (hp : capacities p)
    (r : Fin (1+k)) (bound : p (r-1)+p (r+1)≤2/5*(1-p r)) :
    p (leftSite r (lastOf (by decide : 0<1)))*p (rightSite r (firstOf kp))+
    p (leftSite r (firstOf (by decide : 0<1)))*p (rightSite r (lastOf kp))≤
      2/5*((∑ i : Fin 1,p (leftSite r i))*(∑ j : Fin k,p (rightSite r j))) := by
  have data := ends (by decide : 0<1) kp r
  have sing : lastOf (by decide : 0<1)=firstOf (by decide : 0<1) := Subsingleton.elim _ _
  have firstRight := data.2.1
  rw [sing,data.1] at firstRight ⊢
  have second : rightSite r (lastOf kp)=r-1 := eq_sub_of_add_eq data.2.2
  have left : (∑ i : Fin 1,p (leftSite (k:=k) r i))=p r := by
    rw [Fin.sum_univ_one];exact congrArg p data.1
  have mass := total_arcs (n:=1) (k:=k) p hp r;rw [left] at mass
  rw [left,←firstRight,second]
  have pay := mul_le_mul_of_nonneg_left bound (hp.1 r)
  linear_combination pay-(2/5)*p r*mass

end
end SparseHalfSuite.PentagonGluing
#print axioms SparseHalfSuite.PentagonGluing.ends
#print axioms SparseHalfSuite.PentagonGluing.total_arcs
#print axioms SparseHalfSuite.PentagonGluing.single_budget

