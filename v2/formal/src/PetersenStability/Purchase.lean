import PetersenStability.Choose

namespace L128.PetersenStability
open Erdos128 L128.PetersenCurve L128.Bound23 L128.Universal.Fill L128.Selection Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w X Y A Z : V → ℝ}
    {ε x y h T I B S e d q j : ℝ}


theorem price_at (G : SimpleGraph V) (τ : V → Pattern) (a : Angle) (v : V)
    (hA : ∀u,0≤A u ∧ A u≤X u) :
    weightedDegree G A v≤total A τ a+shadow G X τ a v := by
  have E : av A (fun b=>hit G b v)=weightedDegree G A v := by
    refine Eq.trans ?_ (hit_mass G A v)
    refine sum_congr rfl ?_
    intro b _
    simp only [hit,G.adj_comm]
  have H := signed_average (f:=fun b=>hit G b v-light (τ b) a) (fun u=>(hA u).1)
  have K:=H.trans (average_cap (fun u=>(hA u).2) (fun b=>abs_nonneg _))
  rw [av_sub,E] at K
  exact sub_le_iff_le_add'.mp (le_trans (le_abs_self _) K)

theorem energy_sum (G : SimpleGraph V) (A B : V → ℝ) :
    energy G (fun u=>A u+B u)=energy G A+interaction G A B+energy G B := by
  simpa only [one_mul,one_pow] using energy_affine G A B 1

namespace Encoding

variable {c : Centers G X Y x} (z : Encoding c ε) (p : Near G w X Y ε x y)


include p

theorem single_price (a : Angle) (hA : ∀u,0≤A u ∧ A u≤X u) (hm : ∑u,A u=x/2) :
    interaction G A (c.weight a) ≤ total A z.word a/10+
      x/2*|c.mass a-1/10|+c.err z.word a := by
  have H:=av_mono (c.weight_nn p a) (fun v=>price_at G z.word a v hA)
  rw [av_add,av_const (c.weight_mass a),Near.mean,interaction_symm] at H
  have hn : 0≤total A z.word a := av_nn (fun u=>(hA u).1) (fun u=>light_nn _ _)
  have hu : total A z.word a≤x/2 := by
    have E:=av_mono (fun u=>(hA u).1) (fun u=>light_le (z.word u) a)
    rwa [av_const hm,mul_one] at E
  have K:=mul_le_mul hu (le_refl |c.mass a-1/10|) (abs_nonneg _) (half_pos p.xp).le
  have K:=le_trans (mul_le_mul_of_nonneg_left (le_abs_self (c.mass a-1/10)) hn) K
  unfold Centers.err
  linarith only [K,H]

theorem cross_price (s : Pattern) (hA : ∀u,0≤A u ∧ A u≤X u) (hm : ∑u,A u=x/2) :
    interaction G A (c.pickWeight s) ≤ av A (z.distance s)/10+x/2*(350000*ε)+74000*ε := by
  have E:=sum_le_sum (s:=univ) (fun i _=>z.single_price p (avoid s i) hA hm)
  rw [sum_add_distrib,sum_add_distrib,←mul_sum,←sum_div] at E
  have H : av A (z.distance s)=∑i,total A z.word (avoid s i) :=
    av_sum A univ (fun i u=>light (z.word u) (avoid s i))
  have J : interaction G A (c.pickWeight s)=∑i,interaction G A (c.weight (avoid s i)) := by
    have e (b : V → ℝ) : interaction G A b=av b (weightedDegree G A) :=
      (interaction_eq_degree_sum _ _ _)
    simp only [e]
    exact (sum_aggr (fun i=>c.weight (avoid s i)) (weightedDegree G A)).symm
  have M:=picked_le s (f:=fun a=>|c.mass a-1/10|) (fun _=>abs_nonneg _)
  have K:=picked_le s (f:=c.err z.word) (c.err_nn p z.word)
  rw [J,H]
  exact E.trans (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (M.trans (c.mass_error p)) (half_pos p.xp).le)) (K.trans z.error))

theorem small_word (s : Pattern) : z.nearest s≤4200000*ε := by
  obtain ⟨A,hA,hm,q⟩:=z.quota p s
  have ok (u : V) : 0≤A u+c.pickWeight s u ∧ A u+c.pickWeight s u≤w u :=
    ⟨add_nonneg (hA u).1 (c.pick_range p s u).1,
      (add_le_add (hA u).2 (c.pick_range p s u).2).trans_eq (p.d.join u)⟩
  have ee:= restore p.hw p.H ok (sum_add_distrib.trans (congrArg (· + ∑u,c.pickWeight s u) hm))
  rw [energy_sum] at ee
  have hh : max (1/2-(x/2+∑u,c.pickWeight s u)) 0 ≤350075*ε := by
    exact max_le (by linarith only [p.bounds.left,c.pick_size p s,p.ep]) (by linarith only [p.ep])
  have sm:=energy_mono G (fun u=>(hA u).1) (fun u=>(hA u).2)
  unfold lowerT at ee
  linarith only [ee,hh,sm,p.bounds.small_cost,p.bounds.right,c.pick_cost p s,q,
    z.cross_price p s hA hm,mul_le_mul_of_nonneg_right p.bounds.narrow.2.1 p.ep,p.ep]

end Encoding


end
end L128.PetersenStability
#print axioms L128.PetersenStability.price_at
#print axioms L128.PetersenStability.Encoding.cross_price
#print axioms L128.PetersenStability.Encoding.small_word

