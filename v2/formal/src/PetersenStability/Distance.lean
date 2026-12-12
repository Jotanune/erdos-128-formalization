import PetersenStability.Gamma

namespace L128.PetersenStability
open Erdos128 L128.PetersenCurve L128.Bound23 L128.Universal.Fill L128.Selection Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w X Y A Z : V → ℝ}
    {ε x y h T I B S e d q j : ℝ}

abbrev Site (V : Type*) := V × Bool
def plus (u : V) : Site V := (u,false)
def flip (u : Site V) : Site V := (u.1,!u.2)
def signAt (G : SimpleGraph V) (u : Site V) (i : V) :=
  if u.2 then -bit G i u.1 else bit G i u.1
def differ (G : SimpleGraph V) (u z : Site V) (i : V) : ℝ :=
  if signAt G u i=signAt G z i then 0 else 1
def dist (G : SimpleGraph V) (X : V → ℝ) (x : ℝ) (u z : Site V) :=
  av X (differ G u z)/x

section
omit [Fintype V]
theorem flip_flip (u : Site V) : flip (flip u)=u := by simp [flip]
theorem sign_flip (G : SimpleGraph V) (u : Site V) (i : V) :
    signAt G (flip u) i= -signAt G u i := by
  simp only [signAt,flip]
  cases u.2 <;> simp
theorem sign_pair (G : SimpleGraph V) (u : Site V) (i : V) :
    signAt G u i=1 ∨ signAt G u i= -1 := by
  unfold signAt
  split_ifs
  · rcases sign G i u.1 with h|h <;> simp [h]
  exact sign _ _ _
theorem diff_nn (G : SimpleGraph V) (u z : Site V) (i : V) :
    0≤differ G u z i := by unfold differ;split_ifs <;> norm_num
theorem diff_tri (G : SimpleGraph V) (u z v : Site V) (i : V) :
    differ G u v i ≤ differ G u z i+differ G z v i := by
  by_cases e : signAt G u i=signAt G z i
  · simp [differ,e]
  unfold differ
  split_ifs <;> norm_num
theorem diff_flip (G : SimpleGraph V) (u z : Site V) (i : V) :
    differ G u (flip z) i=1-differ G u z i := by
  unfold differ
  rw [sign_flip]
  rcases sign_pair G u i with l|l <;> rcases sign_pair G z i with r|r <;>
    rw [l,r] <;> norm_num
theorem diff_bit (G : SimpleGraph V) (u z i : V) :
    bit G i u*bit G i z=1-2*differ G (plus u) (plus z) i := by
  simp only [differ,signAt,plus,Bool.false_eq_true,if_false]
  rcases sign G i u with l|l <;> rcases sign G i z with r|r <;> rw [l,r] <;> norm_num
end

theorem dist_symm (G : SimpleGraph V) (X : V → ℝ) (x : ℝ) (u z : Site V) :
    dist G X x u z=dist G X x z u := by simp [dist,av,differ,eq_comm]

theorem dist_diag (G : SimpleGraph V) (X : V → ℝ) (x : ℝ) (u : Site V) :
    dist G X x u u=0 := by simp [dist,av,differ]

namespace Near

variable (p : Near G w X Y ε x y)
include p

theorem d0 (u z : Site V) : 0≤dist G X x u z :=
  div_nonneg (av_nn p.d.left (diff_nn G u z)) p.xp.le

theorem tri (u z v : Site V) :
    dist G X x u v ≤ dist G X x u z+dist G X x z v := by
  unfold dist
  rw [←add_div,←av_add]
  exact div_le_div_of_nonneg_right (av_mono p.d.left (diff_tri G u z v)) p.xp.le

theorem inv (u z : Site V) : dist G X x u (flip z)=1-dist G X x u z := by
  unfold dist
  rw [funext (diff_flip G u z),av_sub,av_const p.d.first,mul_one,sub_div,div_self p.xp.ne']

theorem rev (u z : Site V) : dist G X x (flip u) z=1-dist G X x u z := by
  rw [dist_symm,p.inv,dist_symm G X x z u]

theorem swap (u z : Site V) : dist G X x (flip u) (flip z)=dist G X x u z := by
  rw [p.inv,p.rev]
  ring

theorem d1 (u z : Site V) : dist G X x u z≤1 := by
  linarith only [p.inv u z,p.d0 u (flip z)]

theorem corr_eq (u z : V) : corr G X x u z=1-2*dist G X x (plus u) (plus z) := by
  have E : dot G X u z=av X (fun i=>1-2*differ G (plus u) (plus z) i) := by
    refine sum_congr rfl ?_
    intro i _
    rw [diff_bit]
  rw [corr,E,av_sub,av_const p.d.first,av_mul,mul_one,sub_div,div_self p.xp.ne',dist,mul_div_assoc]

end Near

end
end L128.PetersenStability
#print axioms L128.PetersenStability.Near.tri
#print axioms L128.PetersenStability.Near.inv
#print axioms L128.PetersenStability.Near.corr_eq

