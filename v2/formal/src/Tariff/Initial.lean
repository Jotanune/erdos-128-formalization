import Tariff.Sweep

namespace L128.Tariff
open Erdos128 Finset Colours
open scoped Classical
noncomputable section
set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
universe u
open Filter Topology
open Universal (Subweight)
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {w Q P F : V → ℝ} {A : V → V → ℝ}
open Corner
variable {b d k x : ℝ}
namespace Touch
variable (h : Touch G w A Q b d k x)
include h
variable {a s p : ℝ} (t : Stats A Q d k a s p)
include t

theorem contribution :
    a*tau*(d-s) ≤ reward A Q d k := by
  have ha:=h.ap t
  have hs:=h.sk t
  have he:=sub_pos.mpr (hs.trans_lt h.gap)
  have ht:=h.k0
  have hd:=h.dp
  have hx:=h.x0
  apply le_of_mul_le_mul_left _ (by positivity : 0<k+d*k/x)
  calc
    _ = (tau*(k+d*k/x))*(a*(d-s)) := by ring
    _ ≤ (d-k)*d * (a*(d-s)) :=
      mul_le_mul_of_nonneg_right h.price (mul_pos ha he).le
    _ ≤ _ := le_trans (mul_le_mul_of_nonneg_left (h.bill t)
      (mul_nonneg (sub_nonneg.mpr h.gap.le) hd.le)) h.priced

theorem limit_point : p ≤ bound (s+(cutoff-k)) := by
  have hh:=h.budget t
  have hl:=h.k1
  have hs:=h.sp t
  have hu:=h.sk t
  have he : X+(s+(cutoff-k))=x+s := by rw [h.xc];unfold X cutoff;ring
  unfold bound
  rw [he,le_div_iff₀ (add_pos_of_pos_of_nonneg h.x0 hs),show cutoff-(s+(cutoff-k))=k-s by ring]
  exact hh.2.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul h.upper_d (le_add_of_nonneg_right (sub_nonneg.mpr hl)) hs
      (h.dp.le.trans h.upper_d)) (sub_nonneg.mpr hu))

omit t in
theorem impossible : False := by
  obtain ⟨a,s,p,t⟩:=h.have_stats
  let u:=s+(cutoff-k)
  have hl : 0≤u := add_nonneg (h.sp t) (sub_nonneg.mpr h.k1)
  have hu : u≤cutoff := by unfold u;linarith only [h.sk t]
  have hp : 0<lens u := by linarith only [top u hl]
  let r:=p/lens u
  have dom : mass Q+(2*m+m^2)*s ≤ 2*m*lens u := by
    have hh:=h.k1
    unfold lens u m cutoff
    unfold cutoff at hh
    linarith only [hh,h.mc]
  have hr : 0 ≤ r := div_nonneg (h.budget t).1 hp.le
  have hj := h.concentration t hp (by unfold m;norm_num : 0≤m) dom
  have hv := h.contribution t
  unfold reward at hv
  rw [t.mp] at hv
  apply prohibit (D:=d-s) hl hu _ (h.limit_point t) hr (div_mul_cancel₀ _ hp.ne')
  · change (d-s+p/lens u)^2 + tau*(d-s) ≤ p
    apply le_of_mul_le_mul_left _ (h.ap t)
    linarith only [hj,hv]
  · unfold u
    linarith only [h.lower_d]
end Touch

/-- A sharp segment valid at the non-strict half threshold. A hypothetical lower
value determines a *single* strict intermediate threshold in the verified range. -/
theorem initial (h : Scene G w A) (hh : High A w (1/50)) (hp : Subweight w P)
    (hl : 1/2 ≤ mass P) (hu : mass P ≤ 1/2+cutoff) :
    (1/50)*(mass P)/(1-mass P) ≤ E A P := by
  have hm : 0 < mass P := by linarith only [hl]
  have hx : 0 < 1-mass P := by unfold cutoff at hu;linarith only [hu]
  by_contra! hbad
  have hb : E A P*(1-mass P)/mass P < 1/50 :=
    (div_lt_iff₀ hm).mpr ((lt_div_iff₀ hx).mp hbad)
  have ht : max base (E A P*(1-mass P)/mass P)<1/50 :=
    max_lt (by unfold base;norm_num) hb
  obtain ⟨b,hb',hhb⟩ := exists_between ht
  have hc : Continuous (line b A) :=
    ((energy_cont A).mul (continuous_const.sub totalMass_continuous)).sub
      (continuous_const.mul totalMass_continuous)
  have h1 : line b A P≤0 := sub_nonpos.mpr
    ((div_le_iff₀ hm).mp ((le_max_right _ _).trans hb'.le))
  have hs (F : V→ℝ) (hf : Subweight w F) (hr : mass F=1/2) : 0 < line b A F := by
    unfold line;rw [hr]
    linarith only [hh F ⟨hf,hr⟩,hhb]
  obtain ⟨Q,hq,hlq,huq,eq,hi⟩ := contact _ hc (by norm_num) hs hp hl hu h1
  let k := mass Q-1/2
  let x := 1/2-k
  have bad : Touch G w A Q b (2*b/x) k x :=
    ⟨h,hh,hq,(le_max_left _ _).trans hb'.le,hhb,sub_pos.mpr hlq,
      by unfold k;linarith only [huq],by unfold k;ring,rfl,rfl,eq,hi⟩
  exact bad.impossible

end
end L128.Tariff
#check L128.Tariff.Touch.impossible
#print axioms L128.Tariff.Touch.impossible
#check L128.Tariff.initial
#print axioms L128.Tariff.initial
