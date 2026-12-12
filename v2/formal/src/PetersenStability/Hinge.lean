import PetersenStability.Price4

namespace L128.PetersenStability
open Erdos128 L128.PetersenCurve L128.Bound23 L128.Universal.Fill L128.Selection Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w X Y A Z : V → ℝ}
    {ε x y h T I B S e d q j : ℝ}


theorem price_test (s : Fin 5) (l b : Bool) (J : Bucket) : Checked s l b J := by
  rcases (show s=0∨s=1∨s=2∨s=3∨s=4 by omega) with rfl|rfl|rfl|rfl|rfl
  · exact price0 l b J
  · exact price1 l b J
  · exact price2 l b J
  · exact price3 l b J
  · exact price4 l b J

def part (g : Colour) (u : Name → ℝ) : ℝ := ∑a,unit (g a)*u a

theorem unit_box (b : Bool) : 0≤unit b ∧ unit b≤1 := by cases b <;> norm_num [unit]

theorem part_mono (g : Colour) {u v : Name → ℝ} (h : ∀a,u a ≤ v a) :
    part g u≤part g v :=
  sum_le_sum fun a _=>mul_le_mul_of_nonneg_left (h a) (unit_box _).1

def gap (u : Name → ℝ) (q : Hand) : ℝ := max ((level q:ℝ)-part (inside q) u) 0

section
variable (s : Fin 5) (l b : Bool) (J : Bucket) (u : Name → ℝ)

theorem due_mono :
    av (fun q=>(due s l b J q:ℝ)) (fun q=>(level q:ℝ)-part (inside q) u) ≤
      2400*av (basePrice s l) (gap u) := by
  rw [←av_mul]
  apply sum_le_sum
  intro q _
  have P : 0≤(weightNat s l q:ℝ) := Nat.cast_nonneg _
  have T : 0≤gap u q:=le_max_right _ _
  dsimp only [due,basePrice]
  split
  · rw [show (weightNat s l q:ℝ)/2400*(2400*gap u q)=(weightNat s l q:ℝ)*gap u q by ring]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) P
  simp only [Nat.cast_zero,zero_mul]
  positivity

theorem due_eq :
    av (fun q=>(due s l b J q:ℝ)) (fun q=>(level q:ℝ)-part (inside q) u) =
      (deposit s l b J:ℝ)-∑a,(debitN s l b J a:ℝ)*u a := by
  have E (a : Name) : av (fun q=>(due s l b J q:ℝ)) (fun q=>unit (inside q a)) =
      (debitN s l b J a:ℝ) := by
    unfold debitN av
    rw [Nat.cast_sum]
    apply sum_congr rfl
    intro q _
    cases h:inside q a <;> simp [h,unit]
  unfold part
  rw [av_sub,av_sum _ _ (fun a q=>unit (inside q a)*u a)]
  simp only [av_scale,E]
  simp only [deposit,Nat.cast_sum,Nat.cast_mul,av]

theorem penalty_le (a : Name) (h : 0 ≤ u a) (hu : u a ≤ 1) (hs : active J a=false → u a=0) :
    (debitN s l b J a:ℝ)*u a ≤
      (penalty s l b J a:ℝ)+2400*lambda l*(unit (colour s b a)*u a)+(bonus s l b J:ℝ)*u a := by
  cases hJ:active J a
  · rw [hs hJ]
    simp [penalty,hJ]
  have F : (debitN s l b J a:ℝ) ≤
      (penalty s l b J a:ℝ)+2400*lambda l*unit (colour s b a)+(bonus s l b J:ℝ) := by
    rw [←l_eq]
    unfold penalty
    rw [if_pos hJ]
    cases hC:colour s b a <;> simp [unit] <;> exact_mod_cast (by omega)
  linarith only [mul_le_mul_of_nonneg_right F h,
    mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α:=ℝ) (penalty s l b J a))]

end

def reward (s : Fin 5) (l b : Bool) (J : Bucket) (u : Name → ℝ) :=
  if normal s l b J then (3-∑a,u a)/12 else (1:ℝ)/25

theorem offshore (s : Fin 5) (l b : Bool) (J : Bucket) (u : Name → ℝ)
    (hu : ∀a, 0≤u a ∧ u a≤1) (hs : ∀a,active J a=false → u a=0) :
    profit l+reward s l b J u ≤
      av (basePrice s l) (gap u)+lambda l*part (colour s b) u := by
  have E := sum_le_sum (s:=univ) (fun a _=>penalty_le s l b J u a (hu a).1 (hu a).2 (hs a))
  simp only [sum_add_distrib,←mul_sum] at E
  have L := due_mono s l b J u
  rw [due_eq] at L
  have K : (↑(kNat l+(if normal s l b J then 600 else 96)+(∑a,penalty s l b J a)):ℝ) ≤
      (deposit s l b J:ℝ) := by exact_mod_cast price_test s l b J
  push_cast at K
  rw [k_eq] at K
  unfold reward part
  unfold bonus at E
  cases hN:normal s l b J <;> simp only [hN,Bool.false_eq_true,if_false,if_true] at E K ⊢ <;>
    push_cast at E K <;> linarith only [L,E,K]


end
end L128.PetersenStability
#print axioms L128.PetersenStability.price_test
#print axioms L128.PetersenStability.due_eq
#print axioms L128.PetersenStability.penalty_le
#print axioms L128.PetersenStability.offshore

