import Region.Surplus
import Verify.Exchange

/-! E475 averaged on a random oriented edge. The common-neighbour
function vanishes on edges. Its square is the weighted C4 density with
replacement, including the diagonal contribution. -/
namespace L128.Cycles
open Erdos128 Universal Universal.Fill Flags
open scoped Classical
noncomputable section
set_option maxHeartbeats 600000
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w : V → ℝ} {S : Set V}

def K (G : SimpleGraph V) (x y : V) : ℝ := if G.Adj x y then 1 else 0
def co (G : SimpleGraph V) (w : V → ℝ) (r x : V) :=
  lawMean w fun s => K G r s * K G x s

def N (G : SimpleGraph V) (w : V → ℝ) (r : V) := restricted w (neighborSites G r)

omit [Fintype V] in
theorem symm (G : SimpleGraph V) (x y : V) : K G x y = K G y x := by
  simp only [K,G.adj_comm x y]

theorem degree (G : SimpleGraph V) (w : V → ℝ) (x : V) :
    lawMean w (K G x) = weightedDegree G w x := by
  simp only [K,lawMean,weightedDegree,mul_ite,mul_one,mul_zero]

omit [Fintype V] in
theorem as_weight (G : SimpleGraph V) (w : V → ℝ) (r x : V) :
    N G w r x = w x * K G r x := by
  simp only [N,restricted,neighborSites,Set.mem_setOf_eq,K,mul_ite,mul_one,mul_zero]

theorem co_degree (G : SimpleGraph V) (w : V → ℝ) (r x : V) :
    weightedDegree G (N G w r) x = co G w r x := by
  rw [← degree]
  simp only [co,lawMean,as_weight,mul_assoc]

theorem co_zero (tf : TriangleFree G) {r x : V} (hr : G.Adj r x) (w : V → ℝ) :
    co G w r x = 0 := by
  apply Finset.sum_eq_zero
  intro s _
  have hz : G.Adj r s → ¬G.Adj x s := fun hs hx => tf r x s hr hx (G.symm hs)
  by_cases hs : G.Adj r s
  · simp [K,hz hs]
  · simp [K,hs]

theorem co_mass (G : SimpleGraph V) (w : V → ℝ) :
    lawMean w (fun r => lawMean w (co G w r)) = second G w := by
  have he (r : V) : lawMean w (co G w r) =
      lawMean w (fun s => K G r s * weightedDegree G w s) := by
    unfold co
    rw [avg_reindex]
    simp only [lawMean_smul,symm G _ _,degree]
  simp_rw [he]
  rw [avg_reindex]
  simp only [mean_right,symm G _ _,degree,second,sq]

theorem co_square (G : SimpleGraph V) (w : V → ℝ) (r : V) :
    lawMean w (fun s => K G r s * interaction G (N G w r) (N G w s)) =
      lawMean w (fun x => co G w r x ^ 2) := by
  have hh (s : V) : K G r s * interaction G (N G w r) (N G w s) =
      lawMean w (fun x => (K G r s * K G x s) * co G w r x) := by
    rw [interaction_eq_degree_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    dsimp only
    rw [as_weight,co_degree,symm G s x]
    ring
  simp_rw [hh]
  rw [avg_reindex]
  simp only [mean_right,sq,co]

theorem cycle_upper (tf : TriangleFree G) (hw : Normalized w) (mc : MaxCut G w S) :
    lawMean w (fun r => lawMean w (fun x => co G w r x ^ 2)) ≤
      density G w * surplus G w S := by
  rw [← avg_degree,← mean_right]
  refine mean_mono hw.1 fun r => ?_
  rw [← co_square,← degree,← mean_right]
  refine mean_mono hw.1 fun s => ?_
  exact mul_le_mul_of_nonneg_left (mc.E475 tf hw r s) (by simp [K]; split_ifs <;> norm_num)

theorem tangent (tf : TriangleFree G) (w : V → ℝ) (r x : V) (t : ℝ) :
    2*t*co G w r x - t^2*(1-K G r x) ≤ co G w r x ^ 2 := by
  by_cases he : G.Adj r x
  · simp [co_zero tf he w,K,he]
  · simp only [K,if_neg he,sub_zero,mul_one]
    linarith only [sq_nonneg (co G w r x-t)]

theorem cycle_lower (tf : TriangleFree G) (hw : Normalized w) (t : ℝ) :
    2*t*second G w - t^2*(1-density G w) ≤
      lawMean w (fun r => lawMean w (fun x => co G w r x ^ 2)) := by
  have h := mean_mono hw.1 (fun r => mean_mono hw.1 fun x => tangent tf w r x t)
  simp only [lawMean_sub,lawMean_smul,lawMean_const hw,degree,avg_degree,co_mass] at h
  exact h

theorem no_fraction {m d z : ℝ} (hd : 0 < d)
    (h : ∀ t : ℝ, 2*t*m-t^2*d ≤ z) : m^2 ≤ d*z := by
  have hp := h (m/d)
  have he : 2*(m/d)*m - (m/d)^2*d = m^2/d := by field_simp; ring
  rw [he,div_le_iff₀ hd,mul_comm z] at hp
  exact hp

theorem four_cycles (tf : TriangleFree G) (hw : Normalized w) :
    (second G w)^2 ≤ (1-density G w) *
      lawMean w (fun r => lawMean w (fun x => co G w r x ^ 2)) := by
  have hd : 0 < 1-density G w := by
    unfold density
    linarith only [weighted_mantel_normalized G tf hw]
  exact no_fraction hd (cycle_lower tf hw)

theorem spectral_total (tf : TriangleFree G) (hw : Normalized w) (mc : MaxCut G w S) :
    (density G w)^3 ≤ (1-density G w) * surplus G w S := by
  have hd : 0 ≤ density G w := mul_nonneg (by norm_num) (energy_nonneg _ hw.1)
  have hh : density G w ≤ 1/2 := by
    unfold density
    linarith only [weighted_mantel_normalized G tf hw]
  rcases hd.eq_or_lt with hz | hp
  · rw [← hz]
    simpa using mc.surplus_nonneg hw
  have hv : density G w ^ 2 ≤ second G w := sub_nonneg.mp (variance_nonneg G hw)
  have hs := (four_cycles tf hw).trans (mul_le_mul_of_nonneg_left
    (cycle_upper tf hw mc) (by linarith))
  rw [sq] at hs
  have hl := (mul_self_le_mul_self (sq_nonneg _) hv).trans hs
  apply le_of_mul_le_mul_left _ hp
  linarith only [hl]

theorem total_R2B (tf : TriangleFree G) (hw : Normalized w) (mc : MaxCut G w S)
    (hd : 7/40 < density G w) : 343/52800 < surplus G w S := by
  have hc : (7/40:ℝ)^3 < density G w ^ 3 := pow_lt_pow_left₀ hd (by norm_num) (by decide)
  have hu := mul_le_mul_of_nonneg_right
    (show 1-density G w ≤ 1-7/40 by linarith) (mc.surplus_nonneg hw)
  linarith only [hc,hu,spectral_total tf hw mc]

end
end L128.Cycles
#print axioms L128.Cycles.four_cycles
#print axioms L128.Cycles.spectral_total
#print axioms L128.Cycles.total_R2B
