import Universal.Light
import Region.Cut

/-! S130 §4. Retaining a zero-energy subweight of the purchase.
The independent part and the two real parameters may vary at each node. -/
namespace L128.Universal.Price
open Erdos128
open scoped Classical
noncomputable section
set_option maxHeartbeats 600000
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w P A : V → ℝ}
variable {b a d s τ z : ℝ}

theorem independent_mass (ce : NoCheapHalf G w b) (hb : 0 < b)
    (hp : Subweight w P) (ha : Subweight P A) (hz : energy G A = 0)
    (hm : ∑ v, A v = a) : a < 1/2 := by
  by_contra! h
  have hw : Subweight w A := fun v => ⟨(ha v).1,(ha v).2.trans (hp v).2⟩
  have hu := proportional ce hw hm h
  exact (show 0 < 4*b*a^2 by
    have : 0 < a := by linarith
    positivity).not_ge (hu.trans_eq hz)

theorem retain (ce : NoCheapHalf G w b) (hb : 0 < b)
    (hp : Subweight w P) (ha : Subweight P A) (hz : energy G A = 0)
    (hm : ∑ v, A v = a) (hm' : ∑ v, P v = (1+d)/2) (hd : 0 ≤ d) :
    2*b + 2*b/(1-2*a)*d ≤ 2*energy G P := by
  let R := fun v => P v-A v
  let u := (1-2*a)/(1-2*a+d)
  have he (v : V) : A v+R v = P v := by unfold R; ring
  have hn (v : V) : 0 ≤ R v := sub_nonneg.mpr (ha v).2
  have h₀ : 0 < 1-2*a := by linarith only [independent_mass ce hb hp ha hz hm]
  have h₁ : 0 < 1-2*a+d := by linarith
  have hu : 0 ≤ u := div_nonneg h₀.le h₁.le
  have hu' : u ≤ 1 := (div_le_one h₁).mpr (by linarith)
  have hu₂ : u*(1-2*a+d) = 1-2*a := div_mul_cancel₀ _ h₁.ne'
  have hf : PhysicalHalf w (fun v => A v+u*R v) := by
    refine ⟨fun v => ⟨add_nonneg (ha v).1 (mul_nonneg hu (hn v)),?_⟩,?_⟩
    · exact (add_le_add_left (mul_le_of_le_one_left (hn v) hu') _).trans
        ((he v).le.trans (hp v).2)
    · rw [Finset.sum_add_distrib,← Finset.mul_sum,hm]
      unfold R
      rw [Finset.sum_sub_distrib,hm',hm]
      linarith only [hu₂]
  have h := ce _ hf
  rw [energy_affine,hz] at h
  have hv : (fun v => A v+1*R v) = P := by funext v; simpa using he v
  have hq : energy G P = interaction G A R + energy G R := by
    conv_lhs => rw [← hv,energy_affine,hz]
    ring
  have hk : b ≤ u*energy G P := by
    rw [hq]
    linarith only [h,mul_nonneg (mul_nonneg hu (sub_nonneg.mpr hu')) (energy_nonneg G hn)]
  have hs : b*(1-2*a+d) ≤ (1-2*a)*energy G P := by
    have H := mul_le_mul_of_nonneg_right hk h₁.le
    linarith only [H,congrArg (fun t : ℝ => t*energy G P) hu₂]
  have hdv : 2*b/(1-2*a)*(1-2*a) = 2*b := div_mul_cancel₀ _ h₀.ne'
  apply le_of_mul_le_mul_right _ h₀
  linarith only [hs,congrArg (fun t : ℝ => t*d) hdv]

def tangent (b a τ : ℝ) := 2*b*(1-4*τ+2*a)/(1-2*τ)^2
def retainPrice (b s a τ z d p : ℝ) :=
  p - 2*b - (s-4*b)*d - 2*b*d^2 + ((z+2*b)*d + (s-4*b-tangent b a τ))^2/(4*z)

theorem tangent_le (hb : 0 < b) (ha : a < 1/2) (ht : τ < 1/2) :
    tangent b a τ ≤ 2*b/(1-2*a) := by
  have hp : 0 < 1-2*a := by linarith
  have hq : 0 < 1-2*τ := by linarith
  rw [tangent,div_le_div_iff₀ (sq_pos_of_pos hq) hp]
  linarith only [mul_nonneg hb.le (sq_nonneg (a-τ))]

theorem reprice (b s a τ d p : ℝ) (hz : 0 < z) :
    retainPrice b s a τ z d p =
      p-2*b-tangent b a τ*d + ((z-2*b)*d-(s-4*b-tangent b a τ))^2/(4*z) := by
  unfold retainPrice
  field_simp
  ring

theorem retention (hw : Normalized w) (ce : NoCheapHalf G w b) (hb : 0 < b)
    (hp : Subweight w P) (ha : Subweight P A) (hc : energy G A = 0)
    (hm : ∑ v, A v = a) (hm' : ∑ v, P v = (1+d)/2) (ht : τ < 1/2) (hz : 0 < z) (s : ℝ) :
    (s-density G w)*max (-d) 0 ≤ retainPrice b s a τ z d (2*energy G P) := by
  rcases le_total 0 d with hd|hd
  · rw [max_eq_right (neg_nonpos.mpr hd),mul_zero,reprice _ _ _ _ _ _ hz]
    have hl := tangent_le hb (independent_mass ce hb hp ha hc hm) ht
    exact add_nonneg (by linarith only [retain ce hb hp ha hc hm hm' hd,
      mul_le_mul_of_nonneg_right hl hd]) (div_nonneg (sq_nonneg _) (by positivity))
  · have hs := complement hw hp (y:=-d) (by linarith only [hm'])
    have hu := hs.light_basic ce (neg_nonneg.mpr hd)
    rw [max_eq_left (neg_nonneg.mpr hd),retainPrice]
    apply le_add_of_le_of_nonneg
    · linarith only [hu]
    · exact div_nonneg (sq_nonneg _) (by positivity)

theorem root_retention (tf : TriangleFree G) (hw : Normalized w)
    (ce : NoCheapHalf G w b) (hb : 0 < b)
    (hp : Subweight w P) (hm : ∑ v, P v = (1+d)/2) (v : V) (ht : τ < 1/2) (hz : 0 < z)
    (s : ℝ) : (s-density G w)*max (-d) 0 ≤
      retainPrice b s (weightedDegree G P v) τ z d (2*energy G P) := by
  have ha : Subweight P (restricted P (neighborSites G v)) := by
    intro u
    by_cases h : G.Adj v u <;> simp [restricted,neighborSites,h,(hp u).1]
  exact retention hw ce hb hp ha
    (energy_restricted_independent G P _ (neighborhood_independent G tf v)) rfl hm ht hz s

end
end L128.Universal.Price
#print axioms L128.Universal.Price.retain
#print axioms L128.Universal.Price.root_retention
