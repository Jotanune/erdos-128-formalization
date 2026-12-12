import Tariff.Corner
import Tariff.Variance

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

namespace Corner

theorem top (u : ℝ) (h : 0 ≤ u) : 1/10 < lens u := by
  unfold lens m
  linarith only [h]
theorem strict (u : ℝ) (hl : 0 ≤ u) (hu : u ≤ cutoff) :
    0 < (lower-u+bound u/lens u)^2 + tau*(lower-u)-bound u := by
  have ht:=positive u hl hu
  have hp : 0<lens u := by linarith only [top u hl]
  have hx : 0<X+u := by unfold X; linarith only [hl]
  unfold bound
  field_simp
  unfold obstruction at ht
  linarith only [mul_pos ht hx]
theorem small (u : ℝ) (hl : 0≤u) (_hu : u≤cutoff) : 4*bound u ≤ (lens u)^2 := by
  have hx : 0<X+u := by unfold X; linarith only [hl]
  have ht : bound u≤1/400 := by
    unfold bound
    rw [div_le_iff₀ hx]
    unfold upper X cutoff
    nlinarith only [hl,sq_nonneg (u-479/10000)]
  nlinarith only [ht,top u hl]

theorem prohibit {r u D p : ℝ} (hl : 0 ≤ u) (hu : u ≤ cutoff) (hD : lower-u≤D)
    (hp' : p≤bound u) (hr : 0≤r) (pr : r*lens u=p)
    (hh : (D+r)^2 + tau*D ≤ p) : False := by
  let L:=lens u
  let f:=bound u
  let z:=lower-u
  have z0 : 0≤z := by unfold z lower;unfold cutoff at hu;linarith
  have τ : 0≤tau := by unfold tau;norm_num
  have lo : (z+r)^2+tau*z≤p := le_trans
    (add_le_add (pow_le_pow_left₀ (add_nonneg z0 hr) (add_le_add_right hD r) 2)
      (mul_le_mul_of_nonneg_left hD τ)) hh
  have sq : (z+r)^2 ≤ p := le_trans (le_add_of_nonneg_right (mul_nonneg τ z0)) lo
  have hpq:=small u hl hu
  have lp : 0<L := by unfold L;linarith only [top u hl]
  let w:=f/L
  have we : w*L=f := div_mul_cancel₀ _ lp.ne'
  have wr : r≤w := le_of_mul_le_mul_right (by rw [we]; exact pr.trans_le hp') lp
  have aux : 2*L*(z+r)+(f-p)≤L^2 := by
    change 4*f≤L^2 at hpq
    change p≤f at hp'
    linarith only [sq,hpq,hp',sq_nonneg (L-2*(z+r))]
  have hh' : 0≤L-(2*z+w+r) := by
    change r*L=p at pr
    apply nonneg_of_mul_nonneg_right _ lp
    linarith only [aux,we,pr]
  have hpz:=mul_nonneg (sub_nonneg.mpr wr) hh'
  have hb : 0 < (z+w)^2+tau*z-f := strict u hl hu
  change r*L=p at pr
  linarith only [hb,hpz,lo,we,pr]
end Corner
open Corner
variable {b d k x : ℝ}
namespace Touch
variable (h : Touch G w A Q b d k x)
include h

theorem low_x : X≤x := by
  have hk:=h.k1
  unfold cutoff at hk
  unfold X
  linarith only [hk,h.xc]
theorem upper_d : d≤Corner.upper := by
  apply le_of_mul_le_mul_right _ h.x0
  rw [h.dx]
  have hu:=h.low_x
  unfold X at hu
  unfold Corner.upper
  linarith only [hu,h.b1]
theorem lower_d : Corner.lower-cutoff ≤ d-k := by
  have hb:=h.b0
  have hh:=h.low_x
  have hk:=h.k1
  have hl : Corner.lower≤x := le_trans (by unfold X Corner.lower;norm_num : Corner.lower≤X) hh
  have ht := mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hl)
  have hs : Corner.lower*(1/2-k-x)=0 := by rw [h.xc];ring
  have hh' : Corner.lower*(1/2-cutoff)=2*base := by unfold Corner.lower base cutoff;norm_num
  apply le_of_mul_le_mul_right _ h.x0
  linarith only [ht,hs,hh',hb,h.dx]

theorem low_ratio : Corner.lower*k ≤ d*cutoff := by
  have hk:=h.k1
  have ht : k*x≤cutoff*X := by
    have hm : 0 ≤ 1/2-cutoff-k := by unfold cutoff at *;linarith only [hk]
    rw [h.xc]
    unfold X
    unfold cutoff at *
    nlinarith only [hm,hk,mul_nonneg (sub_nonneg.mpr hk) hm]
  apply le_of_mul_le_mul_right _ h.x0
  have hu:=congrArg (fun z=>z*cutoff) h.dx
  have hl:=h.b0
  unfold cutoff at hu ht ⊢
  unfold X at ht
  unfold Corner.lower
  unfold base at hl
  linarith only [hu,ht,hl]

theorem price : tau*(k+d*k/x)≤(d-k)*d := by
  have hb : d*k/x ≤ (Corner.upper/X)*k := by
    rw [mul_comm d, mul_div_assoc, mul_comm (Corner.upper/X)]
    exact mul_le_mul_of_nonneg_left
      (div_le_div₀ (by unfold Corner.upper;norm_num) h.upper_d (by unfold X;norm_num) h.low_x) h.k0.le
  have hv :=mul_le_mul_of_nonneg_right h.lower_d h.dp.le
  have hh:=h.low_ratio
  unfold Corner.lower cutoff at hv hh
  unfold Corner.upper X at hb
  unfold tau
  linarith only [hb,hv,hh]
end Touch

end
end L128.Tariff
#check L128.Tariff.Corner.prohibit
#print axioms L128.Tariff.Corner.prohibit
#check L128.Tariff.Touch.price
#print axioms L128.Tariff.Touch.price
