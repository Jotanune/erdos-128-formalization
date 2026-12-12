import SweepPrefix
open Finset
namespace SparseHalfSuite.Graphon.Third.Sweep
noncomputable section
set_option maxHeartbeats 1500000
variable {R : Type} [LinearOrder R] [Fintype R]

variable {A B C u v:R→ℝ}

theorem diagonal (A B : R→ℝ) (p : Prefix u) :
    loss A B u=∑ i,A i*B i*u i*(1-u i)/2:=by
  unfold loss tri
  apply sum_congr rfl
  intro i _
  rw [sum_eq_single i]
  · simp [tail,head,lead]
    ring
  · intro j _ ne
    rcases lt_or_gt_of_ne ne with a|a
    · simp [lead,a.not_gt,ne.symm]
    · rcases p.order _ _ a with h|h
      · simp [tail,h]
      · simp [head,h]
  · exact fun no=>False.elim (no (mem_univ i))

theorem diagonal_rev (A B : R→ℝ) (p : Prefix u) :
    tri (tail A u) (head B u)=loss A B u:=by
  rw [←show loss B A u=tri (tail A u) (head B u) from rfl,diagonal _ _ p,diagonal _ _ p]
  exact sum_congr rfl fun _ _=>by ring

theorem fee_cap (a : ∀ i,0≤A i) (b : ∀ i,0≤B i) (p : Prefix u) :
    2*loss A B u≤fee A B u:=by
  rw [diagonal _ _ p,mul_sum]
  apply sum_le_sum
  intro i _
  by_cases pos : 0<u i
  · rw [if_pos pos]
    nlinarith only [mul_nonneg (mul_nonneg (a i) (b i)) (sq_nonneg (u i-1/2))]
  · rw [le_antisymm (le_of_not_gt pos) (p.bound i).1]
    simp

omit [LinearOrder R] in
theorem fee_le (a : ∀ i,0≤A i) (b : ∀ i,0≤B i) (u : R→ℝ) :
    fee A B u≤fee A B 1:=by
  apply sum_le_sum
  intro i _
  rw [if_pos (show (0:ℝ)<(1:R→ℝ) i from zero_lt_one)]
  split
  · exact le_rfl
  · exact div_nonneg (mul_nonneg (a i) (b i)) (by norm_num)

omit [LinearOrder R] in
theorem fee_total (A B:R→ℝ) : fee A B 1=(∑ i,A i*B i)/4:=by
  simp [fee,sum_div]

theorem fee_cross (a : ∀ i,0≤A i) (b : ∀ i,0≤B i) (q : Prefix v)
    (disj : ∀ i,0<A i → 0<B i → 0<u i → v i=1) :
    2*loss A B v ≤ fee A B v - fee A B u:=by
  unfold fee
  rw [diagonal _ _ q,mul_sum,←sum_sub_distrib]
  apply sum_le_sum
  intro i _
  rcases (a i).eq_or_lt with e|ai
  · simp [←e]
  rcases (b i).eq_or_lt with e|bi
  · simp [←e]
  by_cases pos : 0<u i
  · simp only [if_pos pos,disj i ai bi pos]
    norm_num
  rw [if_neg pos,sub_zero]
  by_cases pv : 0<v i
  · rw [if_pos pv]
    nlinarith only [mul_nonneg (mul_nonneg ai.le bi.le) (sq_nonneg (v i-1/2))]
  · rw [le_antisymm (le_of_not_gt pv) (q.bound i).1]
    simp

end
end SparseHalfSuite.Graphon.Third.Sweep
#print axioms SparseHalfSuite.Graphon.Third.Sweep.diagonal
#print axioms SparseHalfSuite.Graphon.Third.Sweep.diagonal_rev
#print axioms SparseHalfSuite.Graphon.Third.Sweep.fee_cap
#print axioms SparseHalfSuite.Graphon.Third.Sweep.fee_le
#print axioms SparseHalfSuite.Graphon.Third.Sweep.fee_total
#print axioms SparseHalfSuite.Graphon.Third.Sweep.fee_cross
