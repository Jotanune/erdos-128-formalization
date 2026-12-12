import Curve.LightTest

/- The physical profiles. The heavy side does not require the external
partition theorems. For the light side the selection law explicitly
specifies its cost in energy, i.e. with each edge counted once. -/
namespace L128.Curve
open Erdos128 Universal Universal.Price Universal.Fill
noncomputable section
set_option maxHeartbeats 1500000
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w I D : V → ℝ} {u : ℝ}

def SelectionLaw (G : SimpleGraph V) : Prop :=
  ∀ {H : V → ℝ} {a M : ℝ}, (∀ v, 0 ≤ H v) → (∑ v,H v) = M → 0 < M →
    0 ≤ a → a ≤ M → Model G H a (a/M) (8*a^3/(27*M))

def heavyGap (G : SimpleGraph V) (D : V → ℝ) (u : ℝ) :=
  density G D - 2*(23/1000)-4*(23/1000)*u
def lightGap (G : SimpleGraph V) (w I : V → ℝ) (u : ℝ) :=
  density G I - 2*(23/1000)+(density G w - 4*(23/1000))*u

theorem heavy_bound (tf : TriangleFree G) (ce : NoCheapHalf G w (23/1000))
    (hD : Subweight w D) (hm : ∑ i,D i = (1+u)/2) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    u^2*heavyFee u ≤ heavyGap G D u := by
  obtain ⟨k,hk,hm',ht⟩ := choose (pieces_valid tf ce) pieces_cover hD hm hu hu'
  unfold level at ht
  unfold heavyGap density
  linarith only [ht,mul_le_mul_of_nonneg_left (Piece.fees_sound hk hu hm').1 (sq_nonneg u)]

theorem light_cubic (sel : SelectionLaw G) (ce : NoCheapHalf G w (23/1000))
    (h : Split w I D u) (hu : 0 ≤ u) (j : ℝ) :
    u^2*(4*(23/1000)+(j-4/27)*u)+u*(heavyGap G D u-j*u^2) ≤ lightGap G w I u := by
  have hp : 0 < 1+u := by linarith
  have m := sel (a:=u/2) (fun v => (h.rest v).1) h.other (by linarith) (by linarith) (by linarith)
  rw [show (u/2)/((1+u)/2) = u/(1+u) by field_simp,
      show 8*(u/2)^3/(27*((1+u)/2)) = (4/27)*u^3/(2*(1+u)) by field_simp;ring] at m
  unfold heavyGap lightGap density
  have hc := h.light_cubic ce hu m
  unfold density at hc
  linarith only [hc]

theorem light_deterministic (ce : NoCheapHalf G w (23/1000))
    (h : Split w I D u) (hu : 0 ≤ u) (j : ℝ) :
    u^2*(2*(23/1000)+j*u)+u*(heavyGap G D u-j*u^2) ≤ lightGap G w I u*(1+u) := by
  have hp : 0 < 1+u := by linarith
  have hc := mul_le_mul_of_nonneg_right (h.light_proportional ce hu) hp.le
  have he : u/(1+u)*(2*energy G D)*(1+u) = u*(2*energy G D) := by field_simp
  unfold heavyGap lightGap density
  unfold density at hc
  linarith only [hc,he]

theorem light_bound (sel : SelectionLaw G) (tf : TriangleFree G)
    (ce : NoCheapHalf G w (23/1000)) (h : Split w I D u)
    (hu : 0 ≤ u) (hu' : u ≤ 1) : u^2*lightFee u ≤ lightGap G w I u := by
  obtain ⟨k,hk,hm,ht⟩ := choose (pieces_valid tf ce) pieces_cover h.rest h.other hu hu'
  obtain ⟨_,h1,h2⟩ := Piece.fees_sound hk hu hm
  have hw : 0 ≤ heavyGap G D u-k.coeff*u^2 := by
    unfold level at ht
    unfold heavyGap density
    linarith only [ht]
  rcases le_total u (1/2) with ha|ha
  · linarith only [light_cubic sel ce h hu k.coeff,mul_nonneg hu hw,
      mul_le_mul_of_nonneg_left (h1 ha) (sq_nonneg u)]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < 1+u)
  linarith only [light_deterministic ce h hu k.coeff,mul_nonneg hu hw,
    mul_le_mul_of_nonneg_left (h2 ha) (sq_nonneg u)]

theorem linked_bound (sel : SelectionLaw G) (tf : TriangleFree G)
    (ce : NoCheapHalf G w (23/1000)) (h : Split w I D u)
    (hu : 0 ≤ u) (hu' : u ≤ 1) :
    u*(heavyGap G D u - (21/250)*u^2)/(1+u) ≤ lightGap G w I u - (117/2000)*u^2 := by
  have hp : 0 < 1+u := by positivity
  apply (div_le_iff₀ hp).mpr
  rcases le_total u (1/2) with ha|ha
  · have hw : 0 ≤ heavyGap G D u-21/250*u^2 := by
      have hh := heavy_bound tf ce h.rest h.other hu hu'
      unfold heavyFee at hh
      linarith only [hh,mul_le_mul_of_nonneg_left
        (le_max_left (21/250:ℝ) (4*(23/1000)/(1+u/7))) (sq_nonneg u)]
    have hc : u*(heavyGap G D u - (21/250)*u^2) ≤ lightGap G w I u - (117/2000)*u^2 := by
      linarith only [light_cubic sel ce h hu (21/250),sq_nonneg u,
        mul_nonneg (sq_nonneg u) (sub_nonneg.mpr ha)]
    exact hc.trans (le_mul_of_one_le_right ((mul_nonneg hu hw).trans hc) (by linarith))
  · linarith only [light_deterministic ce h hu (21/250),sq_nonneg u,
      mul_nonneg (sq_nonneg u) (sub_nonneg.mpr ha)]

theorem dense_bound (sel : SelectionLaw G) (tf : TriangleFree G)
    (ce : NoCheapHalf G w (23/1000)) (h : Split w I D u)
    (hu : 0 ≤ u) (hu' : u ≤ 1) (hr : 59/200 ≤ density G w) :
    37/500*u^2 ≤ lightGap G w I u := by
  rcases le_total u (13/50) with ha|ha
  · have hw : 0 ≤ heavyGap G D u-2/25*u^2 := by
      have he := base_start tf ce h.rest h.other hu hu'
      unfold level at he
      unfold heavyGap density
      linarith only [he]
    linarith only [light_cubic sel ce h hu (2/25),sq_nonneg u,mul_nonneg hu hw,
      mul_nonneg (sq_nonneg u) (sub_nonneg.mpr ha)]
  · have hn : 0 ≤ density G I := mul_nonneg (by norm_num) (energy_nonneg _ (fun v => (h.bought v).1))
    unfold lightGap
    linarith only [hn,ha,mul_le_mul_of_nonneg_right hr hu,
      mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hu')]

theorem profiles (sel : SelectionLaw G) (tf : TriangleFree G) (ce : NoCheapHalf G w (23/1000))
    (h : Split w I D u) (hu : 0 ≤ u) :
    2*(23/1000)*(1+u)^2/(1-loss u) ≤ density G D ∧
    u^2*heavyFee u ≤ heavyGap G D u ∧
    u^2*lightFee u ≤ lightGap G w I u ∧
    u*(heavyGap G D u - (21/250)*u^2)/(1+u) ≤ lightGap G w I u - (117/2000)*u^2 ∧
    (59/200 ≤ density G w → 37/500*u^2 ≤ lightGap G w I u) := by
  have hu' : u ≤ 1 := by
    linarith only [h.mass,Finset.sum_nonneg (s:=Finset.univ) fun i _ => (h.bought i).1]
  refine ⟨?_,heavy_bound tf ce h.rest h.other hu hu',light_bound sel tf ce h hu hu',
    linked_bound sel tf ce h hu hu',dense_bound sel tf ce h hu hu'⟩
  have hp : 0 < 1-loss u := by unfold loss;linarith only [min_le_right (u^2) (1/25:ℝ)]
  apply (div_le_iff₀ hp).mpr
  unfold density
  linarith only [deletion tf ce le_rfl h.rest h.other hu]

end
end L128.Curve
#print axioms L128.Curve.heavy_bound
#print axioms L128.Curve.light_bound
#print axioms L128.Curve.profiles

