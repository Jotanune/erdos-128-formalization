import PetersenStability.Parameters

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

theorem left : 2/5-35*ε≤x := by
  by_contra! hsmall
  have xh : x<2/5 := by linarith only [hsmall,b.ep]
  have src : x^2*B≤4/25*h^2 := by
    linarith only [b.B0,mul_le_mul_of_nonneg_right (show T≤1/50 by linarith only [b.L,b.ep]) (sq_nonneg h)]
  have bx : x^2*B≤h/50 := by
    linarith only [src,mul_le_mul_of_nonneg_left (show h≤1/8 by linarith only [b.H,b.xl]) b.hp.le]
  have by' := mul_le_mul_of_nonneg_right (show y+1/10≤29/40 by linarith only [b.Y,b.xl])
    (mul_nonneg (sq_nonneg x) b.bp.le)
  have br : 23*h/2000 ≤ h*x/20-B*x^2*(y+1/10)/2 := by
    linarith only [b.xl,mul_lt_mul_of_pos_left b.xl b.hp,by',bx]
  have sm : 0 < (2/5-x)*h := mul_pos (sub_pos.mpr xh) b.hp
  have lo : 2/5-x>35*ε := by linarith only [hsmall]
  have a := mul_le_mul_of_nonneg_left br (sub_pos.mpr xh).le
  have c := mul_lt_mul_of_pos_right lo b.hp
  have t := mul_le_mul_of_nonneg_right xh.le (mul_nonneg b.ep b.hp.le)
  have u := mul_nonneg (mul_nonneg b.ep b.bp.le) (sq_nonneg x)
  linarith only [b.expand,mul_nonneg b.xp.le b.merged,sm,a,c,t,u]

theorem e_cap : x*e≤-(x-2/5)/100+(1+x)*ε := by
  have h := mul_nonneg (sq_nonneg (x-2/5)) (show 0≤x+3/10 by linarith only [b.xp])
  linarith only [b.factor,h]

theorem right : x≤2/5+150*ε := by
  linarith only [b.e_cap,mul_nonneg b.xp.le b.signed.2,mul_le_mul_of_nonneg_right b.xu.le b.ep]

theorem e_small : e ≤ 5*ε := by
  linarith only [b.e_cap,mul_le_mul_of_nonneg_right b.xl.le b.signed.2,
    mul_le_mul_of_nonneg_right b.xu.le b.ep,b.left,b.ep]

theorem narrow : 399999/1000000 ≤ x ∧ x ≤ 400001/1000000 ∧
    599999/1000000 ≤ y ∧ y ≤ 600001/1000000 ∧
    99999/1000000 ≤ h ∧ h ≤ 100001/1000000 := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith only [b.left,b.right,b.eu,b.H,b.Y]

theorem slopes : 99/10000≤B ∧ B≤101/10000 ∧ 29/1000≤h*x-B := by
  obtain ⟨a,c,-,-,u,v⟩ := b.narrow
  have hm := pow_le_pow_left₀ (by norm_num) u 2
  have hp := pow_le_pow_left₀ b.hp.le v 2
  have xm := pow_le_pow_left₀ (by norm_num) a 2
  have xp := pow_le_pow_left₀ b.xp.le c 2
  have mn : 99/10000 ≤ B := by
    apply (mul_le_mul_left (pow_pos b.xp 2)).mp
    linarith only [b.B0,hm,xp,mul_le_mul_of_nonneg_right
      (show 19999/1000000≤T by linarith only [b.L,b.eu]) (sq_nonneg h)]
  have mx : B ≤101/10000 := by
    apply (mul_le_mul_left (pow_pos b.xp 2)).mp
    linarith only [b.B0,hp,xm,mul_le_mul_of_nonneg_right
      (show T≤1/50 by linarith only [b.L,b.ep]) (sq_nonneg h)]
  exact ⟨mn,mx,by linarith only [mx,mul_le_mul u a (by norm_num) b.hp.le]⟩

end Bounds

end
end L128.PetersenStability
#print axioms L128.PetersenStability.Bounds.left
#print axioms L128.PetersenStability.Bounds.right
#print axioms L128.PetersenStability.Bounds.e_small
#print axioms L128.PetersenStability.Bounds.slopes

