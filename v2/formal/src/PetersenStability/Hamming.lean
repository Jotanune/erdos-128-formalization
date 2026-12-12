import PetersenStability.Threshold

namespace L128.PetersenStability
open Erdos128 L128.PetersenCurve L128.Bound23 L128.Universal.Fill L128.Selection Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w X Y A Z : V → ℝ}
    {ε x y h T I B S e d q j : ℝ}


def negword (s : Pattern) : Pattern := fun i=>!s i
def avoid (s : Pattern) (i : Fin 3) : Angle := (i,!s i)
def ham (s t : Pattern) := ∑i,light t (avoid s i)

theorem negword_negword (s : Pattern) : negword (negword s)=s := by ext;simp [negword]

theorem light_nn (s : Pattern) (a : Angle) : 0≤light s a := by
  unfold light;split_ifs <;> norm_num

theorem light_le (s : Pattern) (a : Angle) : light s a≤1 := by
  unfold light;split_ifs <;> norm_num

theorem ham_same (s : Pattern) : ham s s=0 := by
  unfold ham
  apply sum_eq_zero
  intro i _
  cases h:s i <;> simp [light,avoid,h]

theorem ham_opp (s t : Pattern) : ham (negword s) t=3-ham s t := by
  have E (i : Fin 3) : avoid (negword s) i=flip (avoid s i) := rfl
  simp only [ham,E,light_flip,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
  norm_num

theorem ham_levels (s t : Pattern) : Four (ham s t) := by
  unfold Four ham light
  rw [show (univ:Finset (Fin 3))={0,1,2} by decide, sum_insert (by decide),sum_insert (by decide),sum_singleton]
  split_ifs <;> norm_num

theorem ham_zero (s t : Pattern) : ham s t=0 ↔ t=s := by
  refine ⟨?_,fun h=>by rw [h,ham_same]⟩
  intro h
  funext i
  have L:=single_le_sum (s:=univ) (f:=fun i=>light t (avoid s i))
    (fun i _=>light_nn t (avoid s i)) (mem_univ i)
  change light t (avoid s i)≤ham s t at L
  rw [h] at L
  cases a:s i <;> cases b:t i <;> norm_num [avoid,light,a,b] at L ⊢

theorem ham_ceil (s t : Pattern) : ham s t=3 ↔ t=negword s := by
  rw [←ham_zero,ham_opp]
  constructor <;> intro h <;> linarith

theorem ham0 (s t : Pattern) : max (0-ham s t) 0=0 := by
  rcases ham_levels s t with e|e|e|e <;> rw [e] <;> norm_num

theorem ham1 (s t : Pattern) : max (1-ham s t) 0=if t=s then 1 else 0 := by
  simp only [←ham_zero s t]
  rcases ham_levels s t with e|e|e|e <;> rw [e] <;> norm_num

theorem ham2 (s t : Pattern) : max (2-ham s t) 0=2-ham s t+(if t=negword s then 1 else 0) := by
  simp only [←ham_ceil s t]
  rcases ham_levels s t with e|e|e|e <;> rw [e] <;> norm_num

theorem ham3 (s t : Pattern) : max (3-ham s t) 0=3-ham s t := by
  rcases ham_levels s t with e|e|e|e <;> rw [e] <;> norm_num


end
end L128.PetersenStability
#print axioms L128.PetersenStability.ham_zero
#print axioms L128.PetersenStability.ham_ceil
#print axioms L128.PetersenStability.ham1
#print axioms L128.PetersenStability.ham2

