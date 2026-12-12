import Universal.Deletion

/-! Quadratic deletion potential. Inspired by the integer induction of
open-math-agents, Erdos128.erdos_128.R2.lean, eight_hundred_mul_edges_gt.
This real-weight proof keeps the energy deficit. The same slope works on
both sides of the neighbourhood-deletion breakpoint. -/
namespace L128.OMA.Potential
noncomputable section
set_option maxHeartbeats 600000

def F (b c t : ℝ) := b+4*b*t+c*t^2
def price (b c t : ℝ) := 4*b+2*c*t
def chord (b c t : ℝ) := 4*b+c*t

structure Range (b c : ℝ) : Prop where
  pos : 0 < b
  cap : b < 1/16
  curvature : 0 < c
  upper : c ≤ 1/4
  tangent : c ≤ 8*b
  disc : ∀ t : ℝ, 0 ≤ t → 0 ≤ 2*b*c+(4*b+8*b*c-c)*t+2*c^2*t^2

variable {b c t d M E S : ℝ}

theorem original : Range (1/50) (1/8) := by
  refine ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,?_⟩
  intro t _
  linarith only [sq_nonneg (t-2/5)]

theorem universal (h₁ : 23/1000 ≤ b) (h₂ : b < 1/16) : Range b (4/25) := by
  refine ⟨by linarith,h₂,by norm_num,by norm_num,by linarith,?_⟩
  intro t ht
  linarith only [h₁,mul_le_mul_of_nonneg_right h₁ ht,sq_nonneg (t-241/640)]

theorem Range.slope (h : Range b c) (ht : 0 ≤ t) : 0 < price b c t := by
  have hb := h.pos
  have hc := h.curvature
  unfold price
  positivity

theorem Range.slack (h : Range b c) (ht : 0 ≤ t) (hm : M = 1/2+t) :
    0 < M - 2*price b c t := by
  unfold price
  linarith only [hm,h.cap,mul_le_mul_of_nonneg_right h.upper ht]

theorem Range.short (h : Range b c) (ht : 0 ≤ t) (hm : M = 1/2+t) (d : ℝ) :
    M*(2*price b c t*d - (1+c)*d^2) ≤ 2*price b c t*F b c t := by
  have hp := h.slope ht
  have hc := h.curvature
  have hm' : 0 < M := by linarith
  have hl : 0 ≤ 2*(1+c)*F b c t - M*price b c t := by
    rw [hm]
    unfold F price
    linarith only [h.disc t ht]
  apply le_of_mul_le_mul_left _ (show 0 < 1+c by linarith)
  linarith only [mul_nonneg hp.le hl,mul_nonneg hm'.le (sq_nonneg ((1+c)*d-price b c t))]

theorem Range.long (h : Range b c) (ht : 0 ≤ t) (hm : M = 1/2+t) (d : ℝ) :
    M*((price b c t+chord b c t)*d-d^2) ≤ 2*price b c t*F b c t := by
  have hb := h.pos
  have hc := h.curvature
  have h₁ : 0 ≤ 8*b-c := sub_nonneg.mpr h.tangent
  have h₂ : 0 ≤ 48*b-9/2*c := by linarith
  have hm' : 0 < M := by linarith
  have hl : 0 ≤ 8*price b c t*F b c t - M*(price b c t+chord b c t)^2 := by
    rw [hm]
    unfold F price chord
    linarith only [show 0 ≤ 8*b*(8*b-c)*t by positivity,
      show 0 ≤ c*(48*b-9/2*c)*t^2 by positivity,show 0 ≤ 7*c^2*t^3 by positivity]
  linarith only [hl,mul_nonneg hm'.le (sq_nonneg (2*d-(price b c t+chord b c t)))]

/-- A weak input gives a weak output, a strict input gives a strict output. -/
def Preserves (E B e b : ℝ) := e ≤ b ∧ (E < B → e < b)

theorem Range.transfer (h : Range b c) (ht : 0 ≤ t) (hm : M = 1/2+t)
    (he : E ≤ F b c t)
    (hv : 2*price b c t*E ≤ M*(S-d^2+price b c t*d))
    {D : ℝ} (hd : M*(D-d^2+price b c t*d) ≤ 2*price b c t*F b c t) :
    Preserves E (F b c t) (E-S) (F b c t-D) := by
  have hp := h.slack ht hm
  have hm' : 0 < M := by linarith
  constructor
  · apply le_of_mul_le_mul_left _ hm'
    linarith only [hv,hd,mul_nonneg hp.le (sub_nonneg.mpr he)]
  · intro hn
    apply lt_of_mul_lt_mul_left _ hm'.le
    linarith only [hv,hd,mul_pos hp (sub_pos.mpr hn)]

theorem Range.small_step (h : Range b c) (ht : 0 ≤ t) (hm : M = 1/2+t)
    (he : E ≤ F b c t) (hv : 2*price b c t*E ≤ M*(S-d^2+price b c t*d)) :
    Preserves E (F b c t) (E-S) (F b c (t-d)) := by
  rw [show F b c (t-d) = F b c t - (price b c t*d-c*d^2) by unfold F price; ring]
  apply h.transfer ht hm he hv
  linarith only [h.short ht hm d]

theorem Range.large_step (h : Range b c) (ht : 0 < t) (hm : M = 1/2+t)
    (he : E ≤ F b c t) (hv : 2*price b c t*E ≤ M*(S-d^2+price b c t*d))
    (hd : t ≤ d) : Preserves E (F b c t) (E-t/d*S) b := by
  have hh : Preserves E (F b c t) (E-S) (F b c t-chord b c t*d) :=
    h.transfer ht.le hm he hv (by linarith only [h.long ht.le hm d])
  have hp := ht.trans_le hd
  have hu := mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hd)
  have heq : F b c t - t*chord b c t = b := by unfold F chord; ring
  have hf : t/d*S*d = t*S := by field_simp
  constructor
  · apply le_of_mul_le_mul_right _ hp
    linarith only [hu,mul_le_mul_of_nonneg_left hh.1 ht.le,
      congrArg (fun z : ℝ => z*d) heq,hf]
  · intro hl
    apply lt_of_mul_lt_mul_right _ hp.le
    linarith only [hu,mul_lt_mul_of_pos_left (hh.2 hl) ht,
      congrArg (fun z : ℝ => z*d) heq,hf]

end
end L128.OMA.Potential
#print axioms L128.OMA.Potential.original
#print axioms L128.OMA.Potential.universal
#print axioms L128.OMA.Potential.Range.large_step
