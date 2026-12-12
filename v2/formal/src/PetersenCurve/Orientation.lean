import PetersenCurve.Basket

/- Orient the three pairs so that the words with at most one hit
have total mass at least 1/5. Uniformly buying 1/5 of this set forces
each selected word to have exactly one hit. -/
namespace L128.PetersenCurve
open Erdos128 L128.Bound23 L128.Universal.Fill L128.Selection Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w X Y A Z : V → ℝ} {r : ℝ}

variable {i z u : V}

def Frame.low (M : Frame G X Y) (i : V) := if M.dn i≤1 then X i else 0

namespace Tight
variable (p : Tight G w X Y (2/5))
include p

theorem pole_sum (A : Pole G Y) (hi : 0<X i) :
    hit G A.a i + hit G A.b i = 1 := by
  rw [hit_rev,hit_rev G A.b,hit_bit,hit_bit G i A.b,p.flip A i hi]
  ring

theorem switch_count (M : Frame G X Y) (hi : 0<X i) :
    M.dn i + (p.swap M).dn i=3 := by
  change M.dn i+M.up i=3
  unfold Frame.dn Frame.up
  linarith only [p.pole_sum M.a hi,p.pole_sum M.b hi,p.pole_sum M.c hi]

theorem switch_mass (M : Frame G X Y) : ∑ i,M.low i + ∑ i,(p.swap M).low i=2/5 := by
  rw [←sum_add_distrib,←p.d.first]
  apply sum_congr rfl
  intro i _
  unfold Frame.low
  rcases (p.d.left i).eq_or_lt with he|hi
  · simp [←he]
  have h := p.switch_count M hi
  by_cases a : M.dn i≤1
  · rw [if_pos a,if_neg (show ¬(p.swap M).dn i ≤ 1 by linarith only [h,a]),add_zero]
  have b : 2≤M.dn i := by
    unfold Frame.dn hit at a ⊢
    split_ifs at * <;> norm_num at *
  rw [if_neg a,if_pos (show (p.swap M).dn i ≤ 1 by linarith only [h,b]),zero_add]

theorem low_bounds (M : Frame G X Y) (i : V) : 0≤M.low i ∧ M.low i≤X i := by
  unfold Frame.low
  split_ifs <;> simp [p.d.left i]

theorem low_zero (M : Frame G X Y) : energy G M.low=0 := by
  unfold energy
  suffices hh : ∀ i j, (if G.Adj i j then M.low i*M.low j else 0)=0 by simp [hh]
  intro i j
  rcases (p.low_bounds M i).1.eq_or_lt with h|h
  · simp [←h]
  rcases (p.low_bounds M j).1.eq_or_lt with k|k
  · simp [←k]
  exact if_neg (no_link p.d.left p.small (h.trans_le (p.low_bounds M i).2)
    (k.trans_le (p.low_bounds M j).2))

theorem purchase (M : Frame G X Y) (hc : 1/5 ≤ ∑ i,M.low i) :
    ∑ i,M.low i*(1/10-weightedDegree G M.shop i) ≤ 0 := by
  let m := ∑ i,M.low i
  have hp : 0<m := lt_of_lt_of_le (by norm_num) hc
  have h := fill p.H
    (fun z=>(p.shop_bounds M z).1)
    (fun z=>(p.low_bounds M z).1)
    (fun z=>(add_le_add (p.shop_bounds M z).2 (p.low_bounds M z).2).trans
      ((add_comm _ _).le.trans (p.d.join z).le))
    (show ∑ i,M.low i=m from rfl) (by norm_num) hc hp (by rw [p.shop_mass];norm_num)
  rw [height,p.shop_zero,p.low_zero] at h
  simp only [mul_sub,sum_sub_distrib,←sum_mul,←interaction_eq_degree_sum]
  change m*(1/10)-interaction G M.shop M.low ≤ 0
  refine nonpos_of_mul_nonpos_right ?_ hp
  linarith only [h]

theorem oriented : ∃ M : Frame G X Y,∀ i,0<X i → 1≤M.dn i := by
  obtain ⟨N⟩ := p.frame
  obtain ⟨M,hM⟩ : ∃ M : Frame G X Y, 1/5≤∑ i,M.low i := by
    by_cases h : 1/5≤∑ i,N.low i
    · exact ⟨N,h⟩
    exact ⟨p.swap N,by linarith only [p.switch_mass N,h]⟩
  refine ⟨M,?_⟩
  have h (i : V) (hi : 0<M.low i) : 0≤1/10-weightedDegree G M.shop i := by
    rw [p.shop_price M (hi.trans_le (p.low_bounds M i).2)]
    unfold Frame.low at hi
    split_ifs at hi with hh
    · linarith only [hh]
    exact (lt_irrefl _ hi).elim
  intro i hi
  rcases le_total 1 (M.dn i) with e|e
  · exact e
  have f := zero_on_supp (fun v=>(p.low_bounds M v).1) h (p.purchase M hM)
    (show 0<M.low i by rw [Frame.low,if_pos e];exact hi)
  rw [p.shop_price M hi] at f
  linarith only [f]

end Tight
end
end L128.PetersenCurve
#print axioms L128.PetersenCurve.Tight.oriented

