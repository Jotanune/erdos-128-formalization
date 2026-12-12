import Accord.Rules

/- The hypotheses in Claim.sound consist of executable checks and the graph
data. In particular there is no assumption of independence or positivity of
a proposed row or bound on the density beyond the indicated closed band. -/
namespace L128.Bound23.Lanes.Accord
open Erdos128 Host Host.Plain Universal Universal.Terminal Universal.Nodes Cover
noncomputable section
set_option maxHeartbeats 1500000
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w : V → ℝ}
variable {b : Board} {s : Slab} {x : Term} {p : Scale} {h : Claim}

theorem Claim.sound (hb : b.Valid) (hs : s.test = true) (hp : p.valid s = true)
    (hx : h.check b s p x = true) (tf : TriangleFree G) (hw : Normalized w)
    (hr : Holds s.active (density G w)) :
    (target x:ℝ) * density G w ≤ valueAt s tf w x := by
  obtain ⟨hc,hh,hle,he,_⟩ := Slab.geometry hs hr
  have hn : 0 < s.panel.nodes := by
    rw [Ceiling.check,Bool.and_eq_true,decide_eq_true_eq] at hc
    exact hc.1.2.2.1
  have hpos : 0 < (s.support.hi:ℝ) - s.support.lo :=
    sub_pos.mpr (by exact_mod_cast hle)
  have ht (i : ℕ) :
      0 ≤ prob (s.panel.nodes-1) (atDensity s (density G w)) i :=
    Nodes.nonneg (div_nonneg (sub_nonneg.mpr he.1) hpos.le)
      ((div_le_one hpos).mpr (sub_le_sub_right he.2 _)) _ _
  obtain ⟨hts,hl,hu'⟩ := scaled_endpoints hp
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,Host.each_iff] at hx
  obtain ⟨⟨⟨hg,hu,hd⟩,ha⟩,hall⟩ := hx
  rw [translate hh hg hu hd hall tf hw]
  have guard {j : ℕ} (hj : j ≤ s.panel.nodes-1) (ha : x.group = 1)
      (hx : x.negative = false) {f : Plane} (hf : 0 ≤ f.eval b tf w) :
      (target x:ℝ)*density G w ≤ ((x.multiplier:ℝ)/(x.den*h.g)) *
        bill b s tf w (stepAt j f) := by
    rw [one_bill b tf w f (by omega : j < s.panel.nodes)]
    simp only [target,ha,if_neg (by decide : (1:ℕ) ≠ 0),Int.cast_zero,zero_mul]
    apply mul_nonneg _ (mul_nonneg (ht j) hf)
    simp only [Term.multiplier,hx,Bool.false_eq_true,if_false,Int.cast_natCast]
    positivity
  cases hcase : h.useCase <;>
    rw [hcase] at ha <;>
    simp only [Mechanism.allowed,decide_eq_true_eq] at ha <;>
    simp only [Mechanism.act]
  · obtain ⟨ha,_,hd',hg'⟩ := ha
    rw [objective_bill hb tf hw hn,target,if_pos ha,hd',hg']
    push_cast
    exact le_of_eq (by ring)
  · obtain ⟨ha,_,hk,hj,hx⟩ := ha
    apply guard hj ha hx
    rw [step_eval hb tf hw hk hl]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr he.1))
      (mul_nonneg hts.le (mean_nonneg tf hw _))
  · obtain ⟨ha,_,hk,hj,hx⟩ := ha
    apply guard hj ha hx
    rw [Plane.flip_eval,step_eval hb tf hw hk hu',neg_nonneg]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (sub_nonpos.mpr he.2))
      (mul_nonneg hts.le (mean_nonneg tf hw _))
  · obtain ⟨ha,_,hj,hx⟩ := ha
    apply guard hj ha hx
    rw [quadratic_eval hb tf hw hp]
    exact mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr he.1)) (sub_nonneg.mpr he.2)
  · obtain ⟨ha,_,hk,hj⟩ := ha
    rw [link_bill hb tf hw hp hle hj hk,target,if_neg (by omega),Int.cast_zero,zero_mul,mul_zero]

end
end L128.Bound23.Lanes.Accord
#print axioms L128.Bound23.Lanes.Accord.Claim.sound

