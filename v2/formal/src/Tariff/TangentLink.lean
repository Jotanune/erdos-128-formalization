import Tariff.Last
import Tariff.Tangent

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
variable {d k : ℝ}
open Potential
namespace Step
variable (h : Step G w A Q k d)
include h

def slopeAt (k d : ℝ) := a+2*v*(k-d)+3*c*(k-d)^2-2*d
theorem cleared : tilt k = slopeAt k d*(massAt k)^2 := by
  unfold tilt slopeAt
  rw [← h.degree]
  ring

theorem limits : 0<d ∧ d<1/2 := by
  have ht:=h.kp
  have hn : 0<topD k := by unfold topD cub a v c;positivity
  have hr:=room_pos k h.lo.le h.hi
  unfold room at hr
  rw [←h.degree] at hr hn
  exact ⟨pos_of_mul_pos_left hn h.mp.le,lt_of_mul_lt_mul_right (by linarith only [hr]) h.mp.le⟩

theorem big (s : ℝ) :
    (a+v*k+c*k^2)*s < s^2+slopeAt k d*(s-d) := by
  have hu:=long_pos _ h.lo.le h.hi
  unfold long at hu
  rw [h.cleared,←h.degree] at hu
  have hd : 0 < -4*slopeAt k d*d-(slopeAt k d-(a+v*k+c*k^2))^2 := by
    apply pos_of_mul_pos_left _ (pow_nonneg h.mp.le 4)
    linarith only [hu]
  linarith only [hd,sq_nonneg (2*s+slopeAt k d-(a+v*k+c*k^2))]

theorem middle (s : ℝ) (hs : s≤k) :
    cub k - cub (k-s) < s^2+slopeAt k d*(s-d) := by
  have hslope:=slope_pos _ h.lo.le h.hi
  unfold slope at hslope
  rw [←h.degree] at hslope
  have ht : 0 < d*((1+v+3*c*k)*d-c*d^2-(a+2*v*k+3*c*k^2)) := by
    apply mul_pos h.limits.1
    apply pos_of_mul_pos_left _ (sq_nonneg (massAt k))
    linarith only [hslope]
  have hc : 0 ≤ 1+v+3*c*k-c*(2*d+s) := by
    unfold v c
    linarith only [hs,h.kp,h.limits.2]
  unfold cub slopeAt
  linarith only [ht,mul_nonneg (sq_nonneg (s-d)) hc]

theorem small (s : ℝ) (_hs : s≤k) (hu : k-s≤cutoff)
    (ht : 0 < bridge k (k-s)) :
    cub k-1/50*(1/2+(k-s))/(1/2-(k-s)) < s^2+slopeAt k d*(s-d) := by
  have hr : 0 < 1/2-(k-s) := by unfold cutoff at hu;linarith only [hu]
  unfold bridge at ht
  rw [h.cleared,←h.degree] at ht
  rw [sub_lt_comm,lt_div_iff₀ hr]
  apply lt_of_mul_lt_mul_right _ (pow_nonneg h.mp.le 3)
  linarith only [ht]

end Step

end
end L128.Tariff
#check L128.Tariff.Step.big
#print axioms L128.Tariff.Step.big
#check L128.Tariff.Step.middle
#print axioms L128.Tariff.Step.middle
#check L128.Tariff.Step.small
#print axioms L128.Tariff.Step.small
