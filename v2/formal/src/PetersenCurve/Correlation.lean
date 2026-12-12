import PetersenCurve.Signs

/- Sum over the smaller reference vertex while keeping the larger
reference fixed. Pointwise bounds suffice for the equality argument. -/
namespace L128.PetersenCurve
open Erdos128 L128.Bound23 L128.Universal.Fill L128.Selection Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w X Y A Z : V → ℝ} {r : ℝ}

variable {i u z b v : V}

def hit (G : SimpleGraph V) (u z : V) : ℝ := if G.Adj u z then 1 else 0
def pair (G : SimpleGraph V) (u v z : V) := hit G u z+hit G v z

omit [Fintype V] in
theorem hit_bit (G : SimpleGraph V) (u z : V) : hit G u z=(1+bit G u z)/2 := by
  unfold hit bit
  split_ifs <;> norm_num

theorem hit_mass (G : SimpleGraph V) (Y : V → ℝ) (u : V) :
    ∑ z,Y z*hit G u z = weightedDegree G Y u := by
  apply sum_congr rfl
  intro z _
  by_cases e : G.Adj u z <;> simp [hit,e]

theorem dot_rev (G : SimpleGraph V) (X : V → ℝ) (u z : V) :
    dot G X u z=dot G X z u := by
  apply sum_congr rfl
  intro i _
  rw [mul_comm (bit G i u)]

theorem sum_dot (G : SimpleGraph V) (X Y : V → ℝ) (u : V) :
    ∑ z,Y z*dot G X u z^2 =
    ∑ i,X i*(∑ z,Y z*(bit G i u*bit G i z)*dot G X u z) := by
  simp only [mul_sum]
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun i z =>
      X i*(Y z*(bit G i u*bit G i z)*dot G X u z))]
  apply sum_congr rfl
  intro z _
  rw [pow_two,←mul_assoc]
  conv_lhs => lhs;rhs;unfold dot
  rw [mul_sum,sum_mul]
  apply sum_congr rfl
  intro i _
  ring

namespace Tight
theorem turn_degree (p : Tight G w X Y r) (hu : 0<Y u) (i z : V) :
    2*weightedDegree G (turn G X i u) z = -bit G i u * dot G X u z := by
  have H := deg_affine G (fun _=>0) (column G X u) (-bit G i u) z
  have e : weightedDegree G (fun _=>0) z=0 := by simp [weightedDegree]
  simp only [zero_add,e] at H
  change weightedDegree G (turn G X i u) z=_ at H
  rw [H]
  have h := col_deg G X u z
  rw [p.center_x hu,zero_add] at h
  rw [←h]
  ring

theorem turn_price (p : Tight G w X Y r) (hu : 0<Y u) (i : V) :
    2*interaction G (turn G X i u) (column G Y i) =
      -(∑ z,Y z*(bit G i u*bit G i z)*dot G X u z) := by
  rw [interaction_eq_degree_sum,mul_sum,←sum_neg_distrib]
  apply sum_congr rfl
  intro z _
  rw [mul_left_comm,p.turn_degree hu,column,bit_rev G z i]
  ring

theorem dot_cap (p : Tight G w X Y r) (hu : 0<Y u) :
    ∑ z,Y z*dot G X u z^2 ≤ r^2*(1-r-4*(1/2-r)) := by
  rw [sum_dot]
  calc
    _ ≤ ∑ i,X i*(r*(1-r)-8*height r) := by
      apply sum_le_sum
      intro i _
      rcases (p.d.left i).eq_or_lt with h|h
      · rw [←h,zero_mul,zero_mul]
      exact mul_le_mul_of_nonneg_left
          (by linarith only [p.signed_price h hu,p.turn_price hu i]) h.le
    _ = _ := by rw [←sum_mul,p.d.first,height];ring

theorem dot_same (p : Tight G w X Y r)
    (h : ∀ i,0<X i → bit G i u=bit G i z) : dot G X u z=r := by
  refine (on_supp (g:=fun _ => 1) p.d.left ?_).trans ?_
  · intro i hi
    rw [h i hi,sign_sq]
  simpa only [mul_one] using p.d.first

theorem dot_neg (p : Tight G w X Y r) (hu : 0<Y u) (hz : 0<Y z) (e : G.Adj u z) :
    dot G X u z= -r := by
  unfold dot
  refine (on_supp (g:=fun _ => -1) p.d.left ?_).trans ?_
  · intro i hi
    rw [p.opposite hi hu hz e,neg_mul,sign_sq]
  rw [←sum_mul,p.d.first];ring

theorem same (p : Tight G w X Y r) (hu : 0<Y u) (hv : 0<Y v) (hz : 0<Y z)
    (e : G.Adj u v) (l : G.Adj v z) (hi : 0<X i) :
    bit G i u=bit G i z := by
  rw [p.opposite hi hu hv e,p.opposite hi hv hz l,neg_neg]

theorem pair_mass (p : Tight G w X Y r) (hu : 0<Y u) (hv : 0<Y v) :
    ∑ z,Y z*pair G u v z = 2*(1/2-r) := by
  simp only [pair,mul_add,sum_add_distrib,hit_mass,(p.y_deg hu).2,(p.y_deg hv).2]
  ring

theorem residual (p : Tight G w X Y r) (hu : 0<Y u) (hv : 0<Y v) (e : G.Adj u v)
    (hz : 0<Y z) : 0 ≤ dot G X u z^2-pair G u v z*r^2 := by
  by_cases a : G.Adj u z
  · have t := p.tf z u v (G.symm a) e
    simp [pair,hit,a,t,p.dot_neg hu hz a]
  by_cases b : G.Adj v z
  · have h : dot G X u z=r := p.dot_same (fun _ hi=>p.same hu hv hz e b hi)
    simp [pair,hit,a,b,h]
  simp only [pair,hit,if_neg a,if_neg b,add_zero,zero_mul,sub_zero]
  exact sq_nonneg _

theorem tail (p : Tight G w X Y r) (hu : 0<Y u) (hv : 0<Y v) :
    ∑ z,Y z*(dot G X u z^2-pair G u v z*r^2) ≤ r^2*(5*r-2) := by
  simp only [mul_sub,sum_sub_distrib,←mul_assoc,←sum_mul,p.pair_mass hu hv]
  linarith only [p.dot_cap hu]

theorem friend (p : Tight G w X Y r) (hu : 0<Y u) : ∃ v,0<Y v ∧ G.Adj u v := by
  have h : 0<weightedDegree G Y u := (p.y_deg hu).2.symm ▸ p.hpos
  unfold weightedDegree at h
  obtain ⟨v,hv⟩ := mass_pos h
  by_cases l : G.Adj u v
  · exact ⟨v,by rwa [if_pos l] at hv,l⟩
  simp [l] at hv

theorem floor (p : Tight G w X Y r) : 2/5≤r := by
  obtain ⟨u,hu⟩ := mass_pos (U:=Y) (by rw [p.d.second]; linarith only [p.hu])
  obtain ⟨v,hv,e⟩ := p.friend hu
  have hh : 0≤r^2*(5*r-2) := by
    refine le_trans (sum_nonneg ?_) (p.tail hu hv)
    intro z _
    rcases (p.d.right z).eq_or_lt with h|h
    · rw [←h,zero_mul]
    exact mul_nonneg h.le (p.residual hu hv e h)
  linarith only [nonneg_of_mul_nonneg_right hh (pow_pos p.pos 2)]

end Tight

theorem finite_extension (tf : TriangleFree G) (hw : Normalized w)
    (hr : start≤r) (hu : r<2/5) (hc : cut G w≤budget r) : beta G w < height r := by
  by_contra! h
  obtain ⟨X,Y,p⟩ := tight tf hw hr (by linarith) hc h
  exact hu.not_ge p.floor

end
end L128.PetersenCurve
#print axioms L128.PetersenCurve.Tight.dot_cap
#print axioms L128.PetersenCurve.finite_extension

