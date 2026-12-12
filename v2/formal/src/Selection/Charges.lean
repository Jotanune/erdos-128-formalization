import Selection.SplitGap
import Selection.Direct

namespace L128.Selection
open Erdos128 L128.Universal L128.Universal.Fill
open scoped Classical
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 600000
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {H : V → ℝ} {a M : ℝ}


variable {k s d : ℝ}

def charge (k s a d : ℝ) :=
  let p := (1-a)/(k-a)
  2*(p*d+(p^2+(3-k)*(1-p)^2)*(k*s/2-d))+(k-1)*(k-2)^2/4

theorem charge_identity (s d : ℝ) (hp : 0 < k-a) :
    (k-a)^2*(16/27-charge k s a d) =
      gap k s a + 2*(k-1)*(a-(k-2)^2)*(d-(s^2+(s-a)/3)) := by
  unfold charge gap
  dsimp only
  field_simp
  ring

theorem charge_limit (hl : 7/3 ≤ k) (hu : k ≤ 11/4)
    (hs : k/3-1/24 ≤ s) (ht : s ≤ 1) (ha : a ≤ 1)
    (hd : s^2+(s-a)/3 ≤ d) (he : d ≤ a) : charge k s a d < 16/27 := by
  have hb : (3*s^2+s)/4 ≤ a := by linarith only [hd,he]
  have hi : 53/72 ≤ s := by linarith only [hl,hs]
  have hj : 9/16 ≤ a := by
    linarith only [hi,hb,mul_self_le_mul_self (by norm_num) hi]
  have hk : (k-2)^2 ≤ a := by
    linarith only [hj,mul_self_le_mul_self (show 0 ≤ k-2 by linarith)
      (show k-2 ≤ 3/4 by linarith)]
  have hp : 0 < k-a := by linarith
  apply sub_pos.mp
  apply pos_of_mul_pos_right _ (sq_nonneg (k-a))
  rw [charge_identity _ _ hp]
  exact add_pos_of_pos_of_nonneg (split_gap k s a hl hu hs ht hb ha)
    (mul_nonneg (mul_nonneg (by linarith only [hl]) (sub_nonneg.mpr hk))
      (sub_nonneg.mpr hd))

theorem blend_cost {p m : ℝ} (hk : 0 < k) (hl : 0 < k-1) (hm : 2*m=k*s)
    (hp : p=(1-a)/(k-a)) (d : ℝ) :
    2*k*((1*(1*p*d+p^2*(m-d))+(k-1)*((1-2*((k-1-1)/(k-1)))*
      (0*(1-p)*d+(1-p)^2*(m-d))+(k-1-1)^2/8))/k) = charge k s a d := by
  rw [show m=k*s/2 by linarith only [hm]]
  unfold charge
  dsimp only
  rw [←hp]
  field_simp
  ring

end
end L128.Selection
#print axioms L128.Selection.charge_identity
#print axioms L128.Selection.charge_limit
#print axioms L128.Selection.blend_cost
