import Tariff.Savings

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

structure Stats (A : V → V → ℝ) (Q : V → ℝ) (d k a s p : ℝ) : Prop where
  ma : mass (short Q A k)=a
  ms : lawMean (short Q A k) (D A Q)=a*s
  mp : lawMean (short Q A k) (gain A Q d)=a*p

theorem concave {u v d x k s : ℝ} (hd : 0<d) (hx : 0<x) (hk : 0<k) (hu : 0≤u)
    (bound : v*(x+u) ≤ d*u*(k-u)) :
    (x+s)^2*v ≤ d*s*(k-s)*(x+s)+d*(x*k-2*x*s-s^2)*(u-s) := by
  apply le_of_mul_le_mul_right _ (add_pos_of_pos_of_nonneg hx hu)
  have he : 0 ≤ d*x*(x+k)*(u-s)^2 := by positivity
  linarith only [he,mul_le_mul_of_nonneg_left bound (sq_nonneg (x+s))]
variable {b d k x : ℝ}
namespace Touch
variable (h : Touch G w A Q b d k x)
include h

theorem have_stats : ∃ a s p,Stats A Q d k a s p := by
  let L:=short Q A k
  refine ⟨mass L,lawMean L (D A Q)/mass L,lawMean L (gain A Q d)/mass L,rfl,?_,?_⟩ <;>
    exact (mul_div_cancel₀ _ h.pos_mass.ne').symm

theorem low_nn (i : V) : 0 ≤ short Q A k i := (h.short_sub i).1
variable {a s p : ℝ} (t : Stats A Q d k a s p)
include t

theorem ap : 0 < a := t.ma ▸ h.pos_mass

theorem sp : 0 ≤ s := by
  have hh : 0 ≤ lawMean (short Q A k) (D A Q) := positive h.low_nn (fun i _=>h.deg i)
  rw [t.ms] at hh
  exact nonneg_of_mul_nonneg_right hh (h.ap t)

theorem sk : s ≤ k := by
  have hh := mono (f:=D A Q) (g:=fun _=>k) h.low_nn (fun i hi=>((short_iff _).mp hi).2.le)
  rw [t.ms,mean_const,t.ma] at hh
  exact le_of_mul_le_mul_left hh (h.ap t)

omit h in
theorem L_mean :
    lawMean (short Q A k) (delta A Q d) = -a*(d-s) := by
  unfold delta
  rw [lawMean_sub,mean_const,t.ms,t.ma]
  ring

theorem bill : a*(d-s) ≤ lawMean Q (Splus A Q d) := by
  have he (i : V) (_ : 0<Q i) :
      delta A Q d i - lim A Q k i*delta A Q d i ≤ Splus A Q d i := by
    unfold lim Splus
    split
    · simpa only [one_mul,sub_self] using le_max_right (delta A Q d i) (0:ℝ)
    simpa only [zero_mul,sub_zero] using le_max_left (delta A Q d i) (0:ℝ)
  have hh := mono h.qp he
  rw [lawMean_sub,shift,h.mean_delta,show times Q (lim A Q k)=short Q A k by rfl,
    L_mean t] at hh
  linarith only [hh]

theorem budget : 0≤p ∧ p*(x+s) ≤ d*s*(k-s) := by
  constructor
  · have hv : 0≤variance A Q d :=
      positive h.qp (f:=fun i=>delta A Q d i ^ 2) (fun _ _=>sq_nonneg _)
    have hh:=h.reward_nn
    unfold reward at hh
    rw [t.mp] at hh
    exact nonneg_of_mul_nonneg_right (by linarith only [hv,hh] : 0≤a*p) (h.ap t)
  have hj:=mono h.low_nn (fun i hi=>concave (s:=s)
    h.dp h.x0 h.k0 (h.deg i) (h.low i ((short_iff _).mp hi).2))
  rw [lawMean_smul,lawMean_add,mean_const,lawMean_smul,lawMean_sub,mean_const,
    t.mp,t.ma,t.ms] at hj
  apply le_of_mul_le_mul_left _ (mul_pos (h.ap t) (add_pos_of_pos_of_nonneg h.x0 (h.sp t)))
  linarith only [hj]
end Touch

end
end L128.Tariff
#check L128.Tariff.Touch.have_stats
#print axioms L128.Tariff.Touch.have_stats
#check L128.Tariff.Touch.bill
#print axioms L128.Tariff.Touch.bill
#check L128.Tariff.Touch.budget
#print axioms L128.Tariff.Touch.budget
