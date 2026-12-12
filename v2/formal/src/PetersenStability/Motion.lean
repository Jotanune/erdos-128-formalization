import PetersenStability.Trim
import PetersenCurve.Correlation

namespace L128.PetersenStability
open Erdos128 L128.PetersenCurve L128.Bound23 L128.Universal.Fill L128.Selection Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w X Y A Z : V → ℝ}
    {ε x y h T I B S e d q j : ℝ}

def drift (G : SimpleGraph V) (w : V → ℝ) (i : V) := ∑ b,PetersenCurve.column G w i b
def prodRow (G : SimpleGraph V) (X Y : V → ℝ) (i u : V) :=
  ∑ z,Y z*(bit G i u*bit G i z)*dot G X u z

theorem rotated_degree (G : SimpleGraph V) (X : V → ℝ) (i u z : V) :
    2*weightedDegree G (turn G X i u) z = -bit G i u*(drift G X u+dot G X u z) := by
  have H := deg_affine G (fun _=>0) (PetersenCurve.column G X u) (-bit G i u) z
  have e : weightedDegree G (fun _=>0) z=0 := by simp [weightedDegree]
  simp only [zero_add,e] at H
  change weightedDegree G (turn G X i u) z=_ at H
  rw [H,mul_left_comm, col_deg]
  rfl

theorem rotated_price (G : SimpleGraph V) (X Y : V → ℝ) (i u : V) :
    2*interaction G (turn G X i u) (PetersenCurve.column G Y i) =
      -prodRow G X Y i u-bit G i u*drift G X u*drift G Y i := by
  rw [interaction_eq_degree_sum,prodRow,drift,drift,mul_sum,←sum_neg_distrib,mul_sum,
    ←sum_sub_distrib]
  apply sum_congr rfl
  intro z _
  rw [mul_left_comm,rotated_degree,drift,PetersenCurve.column,bit_rev G z i]
  ring

theorem signed_cap (G : SimpleGraph V) {f : V → ℝ} (h : ∀ i, -X i≤f i ∧ f i≤X i) :
    energy G f≤energy G X := by
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  split_ifs
  · have a := abs_le.mpr (h i)
    have b := abs_le.mpr (h j)
    exact (le_abs_self _).trans ((abs_mul _ _).le.trans
      (mul_le_mul a b (abs_nonneg _) ((abs_nonneg _).trans a)))
  · exact le_rfl

namespace Near

variable (p : Near G w X Y ε x y)
include p

theorem drift_x (u : V) :
    |drift G X u|=2*x*cError G X x u := by
  rw [drift,col_sum,p.d.first]
  have E : 2*weightedDegree G X u-x=2*x*(column G X x u-1/2) := by
    unfold column
    have := p.xp
    field_simp
    ring
  rw [E,abs_mul,abs_of_pos (show 0<2*x from by linarith only [p.xp])]
  rfl

theorem drift_y (i : V) :
    |drift G Y i|=2*|weightedDegree G Y i-y/2| := by
  rw [drift,col_sum,p.d.second,show 2*weightedDegree G Y i-y=2*(weightedDegree G Y i-y/2) by ring,
    abs_mul,abs_of_pos (show (0:ℝ)<2 by norm_num)]

theorem drift_cap (u : V) : |drift G X u|≤1 := by
  rw [drift,col_sum,p.d.first,abs_le]
  have h := degree_range G p.d.left p.d.first u
  constructor <;> linarith only [h.1,h.2,p.domain.2]

theorem balance_y (i : V) :
    energy G Y+energy G (PetersenCurve.column G Y i)=2*loss G Y i := by
  have H := neigh_split p.tf p.d.right p.d.second i
  have A := energy_affine G (side G Y i) (outside G Y i) 1
  have B := energy_affine G (side G Y i) (outside G Y i) (-1)
  simp only [one_mul,H.join,H.indep] at A
  have same : (fun v=>side G Y i v+ -1*outside G Y i v)=PetersenCurve.column G Y i := by
    funext v
    rw [PetersenCurve.column,bit_rev]
    simp only [outside,side,restricted,neighborSites,Set.mem_setOf,bit]
    split_ifs <;> ring
  rw [same,H.indep] at B
  unfold loss
  linarith only [A,B]

theorem turn_cap (i u v : V) : -X v≤turn G X i u v ∧ turn G X i u v≤X v := by
  unfold turn PetersenCurve.column
  rcases sign G i u with a|a <;> rcases sign G v u with d|d <;> rw [a,d] <;>
    constructor <;> linarith only [p.d.left v]

end Near

end
end L128.PetersenStability
#print axioms L128.PetersenStability.rotated_price
#print axioms L128.PetersenStability.Near.balance_y
#print axioms L128.PetersenStability.Near.turn_cap

