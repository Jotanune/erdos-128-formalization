import PetersenStability.Rows

namespace L128.PetersenStability
open Erdos128 L128.PetersenCurve L128.Bound23 L128.Universal.Fill L128.Selection Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w X Y A Z : V → ℝ}
    {ε x y h T I B S e d q j : ℝ}

def column (G : SimpleGraph V) (X : V → ℝ) (x : ℝ) (j : V) :=
  weightedDegree G X j/x

def base (ε : ℝ) : ℝ := 1/2-160*ε

theorem col_interaction (G : SimpleGraph V) (X A : V → ℝ) (hx : 0<x) :
    x*av A (column G X x)=interaction G X A := by
  rw [←av_mul]
  have h : (fun i=>x*column G X x i)=weightedDegree G X := by
    funext i
    exact mul_div_cancel₀ _ hx.ne'
  rw [h,interaction_eq_degree_sum]
  rfl

theorem fubini (G : SimpleGraph V) (X Y z : V → ℝ) (hx : 0<x) :
    av X (fun i=>av (side G Y i) z)=x*av Y (fun j=>column G X x j*z j) := by
  have E : av X (fun i=>av (side G Y i) z) = av Y (fun j=>weightedDegree G X j*z j) := by
    unfold av weightedDegree
    simp only [mul_sum,sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro v _
    by_cases h : G.Adj v i
    · simp [side,restricted,neighborSites,h,h.symm]
      ring
    have d : ¬G.Adj i v := fun q=>h q.symm
    simp [side,restricted,neighborSites,h,d]
  rw [E,←av_mul]
  unfold column
  simp only [←mul_assoc,mul_div_cancel₀ _ hx.ne']

namespace Near

variable (p : Near G w X Y ε x y)
include p

theorem bp : 0≤ base ε := by unfold base;linarith only [p.et]
theorem bu : base ε≤1/2 := by unfold base;linarith only [p.ep]

theorem col_cap (j : V) : 0≤column G X x j ∧ column G X x j≤1 := by
  unfold column
  have T := neigh_split p.tf p.d.left p.d.first j
  have a : 0≤weightedDegree G X j := T.massA ▸ sum_nonneg fun i _=>T.left i
  have b : 0≤x-weightedDegree G X j := T.massB ▸ sum_nonneg fun i _=>T.right i
  exact ⟨div_nonneg a p.xp.le,(div_le_iff₀ p.xp).mpr (by linarith only [b])⟩

theorem residual_price (i : V) :
    av (side G Y i) (column G X x) ≤
      interaction G X Y/x-base ε*(y-weightedDegree G Y i)+17/20*loss G Y i := by
  let a := weightedDegree G Y i
  let n := y-a
  let h := 1/2-x
  have hn : 298/1000≤n := p.rest i
  have hp : 0<h := p.hp
  have np : 0<n := by linarith only [hn]
  have P : h≤17/20*x*n := by
    linarith only [p.bounds.narrow.2.2.2.2.2,mul_le_mul p.bounds.narrow.1 hn (by norm_num) p.xp.le,
      show h=1/2-x from rfl]
  have f : n^2*lowerT ε ≤ n^2*energy G X+
      n*h*(interaction G X Y-interaction G X (side G Y i))+h^2*loss G Y i :=
    (p.residual_offers i).2
  have b : x*h*base ε ≤ lowerT ε-energy G X := p.bounds.residual
  apply (mul_le_mul_left p.xp).mp
  rw [col_interaction _ _ _ p.xp,mul_add,mul_sub,mul_div_cancel₀ _ p.xp.ne']
  change interaction G X (side G Y i)≤ interaction G X Y - x*(base ε*n)+x*(17/20*loss G Y i)
  apply (mul_le_mul_left (mul_pos np hp)).mp
  linarith only [f,mul_le_mul_of_nonneg_left b (sq_nonneg n),
    mul_le_mul_of_nonneg_right P (mul_nonneg hp.le (p.loss_nn i))]

end Near

end
end L128.PetersenStability
#print axioms L128.PetersenStability.fubini
#print axioms L128.PetersenStability.Near.col_cap
#print axioms L128.PetersenStability.Near.residual_price

