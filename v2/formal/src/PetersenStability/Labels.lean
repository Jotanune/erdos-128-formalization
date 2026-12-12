import PetersenStability.Seed

namespace L128.PetersenStability
open Erdos128 L128.PetersenCurve L128.Bound23 L128.Universal.Fill L128.Selection Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w X Y A Z : V → ℝ}
    {ε x y h T I B S e d q j : ℝ}


def sideTag (b : Bool) (a : Angle) : Place :=
  (a.1,if a.2=b then Sum.inl 0 else Sum.inr 0)

def decodeTag (b : Bool) (s : Place) : Angle :=
  (s.1,Sum.elim (fun _=>b) (fun _=> !b) s.2)

attribute [local instance] Fintype.decidableForallFintype Fintype.decidableExistsFintype

theorem side_inverse :
    (∀b a,decodeTag b (sideTag b a)=a) ∧ (∀b v,sideTag b (decodeTag b v)=v) := by
  decide +kernel

def tagged (b : Bool) : Angle ≃ Place where
  toFun := sideTag b
  invFun := decodeTag b
  left_inv := side_inverse.1 b
  right_inv := side_inverse.2 b

def nearName (j : Fin 4) : Name := Sum.inl j
def farName (b : Bool) (a : Angle) : Name := Sum.inr (sideTag b a)

theorem p_edges :
    (∀j k,¬petersen.Adj (nearName j) (nearName k)) ∧
    (∀b j a,petersen.Adj (nearName j) (farName b a) ↔ mark b j a.1=a.2) ∧
    (∀b a t,petersen.Adj (farName b a) (farName b t) ↔ flip a=t) := by
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem label_sum (b : Bool) (f : Name → ℝ) :
    (∑j,f j)=(∑i,f (nearName i))+(∑a,f (farName b a)) := by
  rw [Fintype.sum_sum_type]
  exact congrArg (fun t=>(∑i,f (nearName i))+t)
    ((tagged b).sum_comp (fun a=>f (.inr a))).symm

theorem labels (b : Bool) (u : Name) : (∃j,u=nearName j) ∨ ∃a,u=farName b a := by
  rcases u with j|z
  · exact Or.inl ⟨j,rfl⟩
  exact Or.inr ⟨decodeTag b z,congrArg Sum.inr (side_inverse.2 b z).symm⟩

theorem debt_split (G : SimpleGraph V) (U : Family V) (b : Bool) :
    debt G U =
    2*(∑a,∑j,debit G U (nearName j) (farName b a))+
    (∑a,vacancy G (U (farName b a)) (U (farName b (flip a)))) := by
  have E (j : Fin 4) : (∑u,debit G U (nearName j) u) =
      ∑a,debit G U (nearName j) (farName b a) := by
    rw [label_sum b]
    have h (k : Fin 4) : debit G U (nearName j) (nearName k)=0 := if_neg (p_edges.1 j k)
    simp only [h,sum_const_zero,zero_add]
  have F (a : Angle) : (∑u,debit G U (farName b a) u) =
      (∑j,debit G U (nearName j) (farName b a))+
      vacancy G (U (farName b a)) (U (farName b (flip a))) := by
    rw [label_sum b]
    congr 1
    · exact sum_congr rfl fun j _=>debit_rev G U _ _
    simp only [debit,p_edges.2.2 b,sum_ite_eq,mem_univ,if_true]
  unfold debt
  rw [label_sum b]
  simp only [E,F,sum_add_distrib]
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun i a=>debit G U (nearName i) (farName b a))]
  ring


end
end L128.PetersenStability
#print axioms L128.PetersenStability.p_edges
#print axioms L128.PetersenStability.label_sum
#print axioms L128.PetersenStability.debt_split

