import PetersenStability.Views

namespace L128.PetersenStability
open Erdos128 L128.PetersenCurve L128.Bound23 L128.Universal.Fill L128.Selection Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w X Y A Z : V → ℝ}
    {ε x y h T I B S e d q j : ℝ}


attribute [local instance] Fintype.decidableForallFintype Fintype.decidableExistsFintype

theorem cost_nat :
    (∀s l,(∑q,weightNat s l q)=2400) ∧
    (∀s l a, (∑q,weightNat s l q*toll q a) + (if away s a then lNat l else 0)=kNat l) ∧
    (∀s l a b,P.Adj a b →
      200+(if away s a && away s b then lNat l else 0)≤
      ∑q, if inside q a && inside q b then weightNat s l q else 0) := by
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem fee_floor (s : Fin 5) (l : Bool) (q : Hand) (h : level q=1) :
    1/200≤ basePrice s l q := by
  unfold basePrice weightNat
  split_ifs <;> norm_num <;> contradiction

theorem base_total (s : Fin 5) (l : Bool) : (∑q,basePrice s l q)=1 := by
  simp only [basePrice,←sum_div,←Nat.cast_sum,cost_nat.1 s l]
  norm_num

def bothIn (g : Colour) (a b : Name) : ℝ := unit (g a)*unit (g b)

theorem both_true (g : Colour) (a b : Name) :
    bothIn g a b=if g a && g b then 1 else 0 := by
  unfold bothIn
  cases g a <;> cases g b <;> norm_num [unit]

theorem l_eq (l : Bool) : (lNat l:ℝ)=2400*lambda l := by
  cases l <;> norm_num [lNat,lambda]

theorem k_eq (l : Bool) : (kNat l:ℝ)=2400*profit l := by
  cases l <;> norm_num [kNat,profit]

theorem lambda_bounds (l : Bool) : 0≤lambda l ∧ lambda l≤1/4 := by
  cases l <;> norm_num [lambda]

theorem law_vertex (s : Fin 5) (l : Bool) (a : Name) :
    av (basePrice s l) (fun q=>(toll q a:ℝ))+lambda l*unit (away s a)=profit l := by
  have E := congrArg (fun n:ℕ=>(n:ℝ)) (cost_nat.2.1 s l a)
  push_cast at E
  rw [k_eq,l_eq] at E
  have h (q : Hand) : basePrice s l q * (toll q a:ℝ)=
      (weightNat s l q:ℝ)*toll q a/2400 := by unfold basePrice;ring
  unfold av
  simp only [h,←sum_div]
  cases h:away s a <;> simp only [h,unit,Bool.false_eq_true,if_false,if_true] at E ⊢ <;>
    linarith only [E]

theorem law_edge (s : Fin 5) (l : Bool) (a b : Name) (h : P.Adj a b) :
    1/12+lambda l*bothIn (away s) a b≤av (basePrice s l) (fun q=>bothIn (inside q) a b) := by
  have E : ((200+(if away s a && away s b then lNat l else 0):ℕ):ℝ)≤
      (((∑q, if inside q a && inside q b then weightNat s l q else 0):ℕ):ℝ) := by
    exact_mod_cast cost_nat.2.2 s l a b h
  push_cast at E
  rw [l_eq] at E
  have F (q : Hand) : basePrice s l q * bothIn (inside q) a b=
      (if inside q a && inside q b then (weightNat s l q:ℝ) else 0)/2400 := by
    rw [both_true]
    unfold basePrice
    split_ifs <;> ring
  unfold av
  rw [both_true]
  simp only [F,←sum_div]
  split_ifs at E ⊢ <;> linarith only [E]


end
end L128.PetersenStability
#print axioms L128.PetersenStability.cost_nat
#print axioms L128.PetersenStability.law_vertex
#print axioms L128.PetersenStability.law_edge

