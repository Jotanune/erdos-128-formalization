import PetersenStability.Encoding

namespace L128.PetersenStability
open Erdos128 L128.PetersenCurve L128.Bound23 L128.Universal.Fill L128.Selection Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w X Y A Z : V → ℝ}
    {ε x y h T I B S e d q j : ℝ}


theorem signed_average {f : V → ℝ} (h : ∀u,0≤X u) :
    |av X f|≤av X (fun u=>|f u|) := by
  apply abs_le.mpr
  constructor
  · have H : 0≤av X (fun u=>|f u|+f u) :=
      av_nn h (fun u=>by linarith only [neg_le_abs (f u)])
    rw [av_add] at H
    linarith only [H]
  exact av_mono h (fun u=>le_abs_self (f u))

def total (X : V → ℝ) (τ : V → Pattern) (a : Angle) := av X (fun b=>light (τ b) a)

theorem flip_total (hx : ∑u,X u=x) (τ : V → Pattern) (a : Angle) :
    total X τ (flip a)=x-total X τ a := by
  simp only [total,light_flip,av_sub,av_const hx,mul_one]

structure Encoding (c : Centers G X Y x) (ε : ℝ) where
  word : V → Pattern
  error : ∑a,c.err word a≤74000*ε
  bias : ∑i,|total X word (plus i)-x/2|≤870000*ε

namespace Near

variable (p : Near G w X Y ε x y)
include p


theorem total_bias (τ : V → Pattern) (a : Angle) (z : V) :
    |total X τ a-x/2|≤ shadow G X τ a z+x*cError G X x z := by
  have K := signed_average (f:=fun b=>hit G b z-light (τ b) a) p.d.left
  have H : av X (fun b=>hit G b z)=weightedDegree G X z := by
    refine Eq.trans ?_ (hit_mass G X z)
    refine sum_congr rfl ?_
    intro b _
    simp only [hit,G.adj_comm]
  rw [av_sub,H] at K
  change |weightedDegree G X z-total X τ a|≤ shadow G X τ a z at K
  have E : x*cError G X x z=|weightedDegree G X z-x/2| := by
    unfold cError column
    rw [←abs_of_pos p.xp,←abs_mul,abs_of_pos p.xp,mul_sub,mul_div_cancel₀ _ p.xp.ne',
      ←mul_div_assoc,mul_one]
  rw [E]
  have A:=abs_le.mp K
  have B:=abs_le.mp (le_refl |weightedDegree G X z-x/2|)
  apply abs_le.mpr
  constructor <;> linarith only [A.1,A.2,B.1,B.2]

end Near

namespace Centers

variable (c : Centers G X Y x) (p : Near G w X Y ε x y)


include p

theorem single_bias (τ : V → Pattern) (a : Angle) :
    89/1000*|total X τ a-x/2|≤ c.err τ a+x*av (c.weight a) (cError G X x) := by
  have h:=av_mono (c.weight_nn p a) (p.total_bias τ a)
  rw [av_const (c.weight_mass a),av_add,av_mul] at h
  exact le_trans (mul_le_mul_of_nonneg_right (c.zone_lower p a) (abs_nonneg _)) h

theorem codes : Nonempty (Encoding c ε) := by
  obtain ⟨τ,h⟩:=c.encode p
  refine ⟨τ,h,?_⟩
  have g : (∑i,c.err τ (plus i))≤74000*ε := by
    rw [both] at h
    exact (le_add_of_nonneg_right (sum_nonneg fun i _=>c.err_nn p τ (flip (plus i)))).trans h
  have E:=sum_le_sum (s:=univ) (fun i _=>c.single_bias p τ (plus i))
  rw [←mul_sum,sum_add_distrib,←mul_sum] at E
  have K : (∑ i,av (c.weight (plus i)) (cError G X x))≤7000*ε :=
    (c.plus_charge p (fun u=>abs_nonneg _)).trans p.column_bound
  linarith only [E,g,mul_le_mul_of_nonneg_left K p.xp.le,
    mul_le_mul_of_nonneg_right p.bounds.narrow.2.1 p.ep,p.ep]

end Centers


end
end L128.PetersenStability
#print axioms L128.PetersenStability.Near.total_bias
#print axioms L128.PetersenStability.Centers.codes

