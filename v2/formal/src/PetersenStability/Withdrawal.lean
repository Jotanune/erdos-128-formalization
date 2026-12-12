import PetersenStability.ColumnBound

namespace L128.PetersenStability
open Erdos128 L128.PetersenCurve L128.Bound23 L128.Universal.Fill L128.Selection Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w X Y A Z : V → ℝ}
    {ε x y h T I B S e d q j : ℝ}

namespace Bounds

variable (b : Bounds ε x y h T I B S e d q j)
include b

theorem reserve : j-fee x y T≤5*ε := by
  have E : fee x y T=S := by
    unfold fee
    rw [←b.S0,mul_div_cancel_left₀ _ b.xp.ne']
  rw [E]
  exact b.signed.1.trans b.e_small

theorem wd_cap : withdrawal x T j-h≤171*ε := by
  have f : (j-fee x y T)/h≤101/2*ε := by
    apply (div_le_iff₀ b.hp).mpr
    linarith only [b.reserve,mul_le_mul_of_nonneg_right b.narrow.2.2.2.2.1 b.ep,b.ep]
  have g : 2*(T-x*h/2)/x≤241/2*ε := by
    apply (div_le_iff₀ b.xp).mpr
    linarith only [b.floor,b.small_cost,mul_le_mul_of_nonneg_right b.narrow.1 b.ep,b.ep]
  have v := b.xp
  have u := b.hp
  have E : withdrawal x T j-h=(j-fee x y T)/h+2*(T-x*h/2)/x := by
    unfold withdrawal fee
    rw [←b.H]
    field_simp
    rw [b.H,b.Y]
    ring
  linarith only [E,f,g]

theorem wd_charge {a : ℝ} (ha : 1/5≤a) (hu : a≤301/1000) (hm : a-y/2≤520*ε) :
    a*withdrawal x T j-j≤64*ε := by
  have w := b.hp
  have v := b.xp
  have E : a*withdrawal x T j-j =
      (j-fee x y T)*(a/h-1)+(2*T/x)*(a-y/2) := by
    unfold withdrawal fee
    rw [←b.H]
    field_simp
    rw [b.H,b.Y]
    ring
  have t : 0≤a/h-1 := by
    apply sub_nonneg.mpr
    exact (one_le_div w).mpr (by linarith only [ha,b.narrow.2.2.2.2.2])
  have s : a/h-1≤21/10 := by
    have := (div_le_iff₀ w).mpr
      (show a≤31/10*h by linarith only [hu,b.narrow.2.2.2.2.1])
    linarith only [this]
  have p := b.tp
  have r : 2*T/x≤101/1000 := by
    apply (div_le_iff₀ v).mpr
    linarith only [b.L,b.ep,b.narrow.1]
  linarith only [E,mul_le_mul_of_nonneg_right b.reserve t,
    mul_le_mul_of_nonneg_right s b.ep,mul_le_mul_of_nonneg_left hm
      (show 0≤2*T/x by positivity),mul_le_mul_of_nonneg_right r b.ep,b.ep]

end Bounds

def excessD (G : SimpleGraph V) (Y : V → ℝ) (x : ℝ) (i : V) :=
  max (weightedDegree G Y i-(1/2-x)) 0

namespace Near

variable (p : Near G w X Y ε x y)
include p

theorem l_nonneg (i : V) : 0≤weightedDegree G Y i := by
  have H := neigh_split p.tf p.d.right p.d.second i
  rw [←H.massA]
  exact sum_nonneg fun v _=>H.left _

theorem withdrawal_fee (i : V) (ha : 1/5≤weightedDegree G Y i) :
    av (side G Y i) (fun u=>withdrawal x (lowerT ε) (energy G Y)-weightedDegree G Y u)≤
      64*ε+loss G Y i := by
  have H := neigh_split p.tf p.d.right p.d.second i
  rw [av_sub,av_const H.massA,p.trace_vol i]
  linarith only [p.bounds.wd_charge ha (p.bound_a i) (by linarith only [p.trace_bound i])]

end Near

end
end L128.PetersenStability
#print axioms L128.PetersenStability.Bounds.wd_cap
#print axioms L128.PetersenStability.Bounds.wd_charge
#print axioms L128.PetersenStability.Near.withdrawal_fee

