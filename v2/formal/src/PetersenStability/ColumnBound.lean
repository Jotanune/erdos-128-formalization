import PetersenStability.Offers

namespace L128.PetersenStability
open Erdos128 L128.PetersenCurve L128.Bound23 L128.Universal.Fill L128.Selection Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w X Y A Z : V → ℝ}
    {ε x y h T I B S e d q j : ℝ}

def cError (G : SimpleGraph V) (X : V → ℝ) (x : ℝ) (j : V) :=
  |column G X x j-1/2|

namespace Near

variable (p : Near G w X Y ε x y)
include p

theorem column_local (i : V) :
    av (side G Y i) (cError G X x)≤1921*ε+257/100*loss G Y i+1/10*tiny G Y i := by
  have H := neigh_split p.tf p.d.right p.d.second i
  unfold tiny cError
  split_ifs with ha
  · have h (u : V) : |column G X x u-1/2|≤(1:ℝ)/2 := by
      rw [abs_le]
      constructor <;> linarith only [(p.col_cap u).1,(p.col_cap u).2]
    have K := av_mono H.left (h:=fun _=>1/2) h
    rw [av_const H.massA] at K
    linarith only [K,ha,p.ep,p.loss_nn i]
  · have D := quantile_abs (fun u=>column G X x u-base ε) (not_lt.mp ha) H.massA H.left
      p.hp p.bounds.narrow.2.2.2.2.2 (p.buy i)
    have h (u : V) :
        |column G X x u-1/2|≤|column G X x u-base ε|+160*ε := by
      have a := abs_le.mp (le_refl |column G X x u-base ε|)
      unfold base at a ⊢
      rw [abs_le]
      constructor <;> linarith only [a.1,a.2,p.ep]
    have K := av_mono H.left h
    rw [av_add,av_const H.massA] at K
    linarith only [D,p.relative_error i,K,p.ep,p.loss_nn i,
      mul_le_mul_of_nonneg_left (p.bound_a i) p.ep]

theorem column_rows :
    av X (fun i=>av (side G Y i) (cError G X x))≤x*(2700*ε) := by
  have Q := av_mono p.d.left p.column_local
  rw [av_add,av_add,av_const p.d.first,av_mul,av_mul] at Q
  linarith only [Q,p.loss_avg,p.tiny_mass,mul_nonneg p.xp.le p.ep]

theorem column_bound : av Y (cError G X x)≤7000*ε := by
  have h := p.column_rows
  rw [fubini G X Y _ p.xp] at h
  have hh (i : V) : cError G X x i ≤ 2*(column G X x i*cError G X x i)+
      2*(column G X x i-1/2)^2 := by
    unfold cError
    rcases le_total (column G X x i-1/2) 0 with hi|hi
    · rw [abs_of_nonpos hi]
      exact le_of_eq (by ring)
    rw [abs_of_nonneg hi]
    linarith only [sq_nonneg (column G X x i-1/2)]
  have Q := av_mono p.d.right hh
  rw [av_add,av_mul,av_mul] at Q
  linarith only [(mul_le_mul_left p.xp).mp h,Q,p.variance,p.ep]

end Near

end
end L128.PetersenStability
#print axioms L128.PetersenStability.Near.column_local
#print axioms L128.PetersenStability.Near.column_rows
#print axioms L128.PetersenStability.Near.column_bound

