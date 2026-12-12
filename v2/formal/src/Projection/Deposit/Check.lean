import Projection.Deposit.Algebra

namespace L128.Bound23.Price.Projection
open Erdos128 Host Host.Plain Flags
open scoped Classical
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
universe u
variable {V : Type u} {G : SimpleGraph V} {w : V → ℝ}

namespace Deposit

structure Tagged where
  key : ℕ
  term : Summand
def attach (z : Summand) : Tagged :=
  let m := z.2.mergeSort (fun i j=>decide (i≤j))
  ⟨m.foldl (fun k i=>32*k+(i+1)) 0,(z.1,m)⟩
def simplify (l : List Summand) :=
  (((l.map attach).mergeSort (fun a b=>decide (a.key≤b.key))).map Tagged.term)
def consume (m : Mon) (c : ℚ) : List Summand → Bool
| [] => decide (c=0)
| (d,u)::xs => if m=u then consume m (c+d) xs
               else decide (c=0) && consume u d xs

def identical (p q : Poly) := consume [] 0 (simplify (p-q).rows)
theorem amount_tag (x : Assignment) (z : Summand) :
    amount x (attach z).term = amount x z := by
  unfold amount mon attach
  dsimp only
  rw [((List.mergeSort_perm _ _).map _).prod_eq]

theorem sorted_amount (x : Assignment) (l : List Summand) :
    ((simplify l).map (amount x)).sum=(l.map (amount x)).sum := by
  simp only [simplify,List.map_map]
  rw [((List.mergeSort_perm _ _).map _).sum_eq]
  simp [Function.comp_def,amount_tag]

theorem consumed (x : Assignment) (m : Mon) (c : ℚ) (l : List Summand)
    (h : consume m c l=true) :
    c*mon x m + (l.map (amount x)).sum=0 := by
  induction l generalizing m c with
  | nil=>
    simp [consume] at h
    simp [h]
  | cons a xs ih=>
    rcases a with ⟨d,u⟩
    rw [consume] at h
    by_cases hmu:m=u
    · subst u
      rw [if_pos rfl] at h
      have he:=ih m (c+d) h
      rw [Rat.cast_add] at he
      simp only [List.map_cons,List.sum_cons,amount]
      linarith only [he]
    · rw [if_neg hmu] at h
      obtain ⟨hc,hs⟩:=Bool.and_eq_true_iff.mp h
      have he:=ih u d hs
      rw [of_decide_eq_true hc]
      simpa only [Rat.cast_zero,zero_mul,zero_add,List.map_cons,List.sum_cons,amount] using he

theorem identical_value {p q : Poly} (h : identical p q=true) (x : Assignment) :
    value x p=value x q := by
  have he:=consumed x [] 0 _ h
  rw [sorted_amount,Rat.cast_zero,zero_mul,zero_add] at he
  exact sub_eq_zero.mp ((value_sub x p q).symm.trans he)

end Deposit
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.Deposit.amount_tag
#print axioms L128.Bound23.Price.Projection.Deposit.sorted_amount
#print axioms L128.Bound23.Price.Projection.Deposit.consumed
#print axioms L128.Bound23.Price.Projection.Deposit.identical_value
