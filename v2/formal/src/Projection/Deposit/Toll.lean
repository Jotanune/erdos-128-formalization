import Projection.Deposit.Axis

namespace L128.Bound23.Price.Projection
open Erdos128 Host Host.Plain Flags
open scoped Classical
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
universe u
variable {V : Type u} {G : SimpleGraph V} {w : V → ℝ}

namespace Deposit

open Universal Universal.Price Curve.Reserve
private theorem rat {u v : ℚ} (h : u≤v) : (u:ℝ)≤v := by exact_mod_cast h
namespace Attached
variable {x : Assignment} {a : Axis} [Fintype V] {I D : V→ℝ} {u : ℝ} (h : Attached x a G w I D u)
include h

theorem priceD {k : ℚ} (hk : k≤21/250) : Valid x (simple (a.tax true k)) := by
  apply simple_valid
  have hh:=Curve.heavy_bound h.scope.tf h.scope.ce h.split.rest h.split.other h.pos h.le
  have he : (k : ℝ) ≤ Curve.heavyFee u := le_trans (by have H:=rat hk;push_cast at H;exact H) (le_max_left _ _)
  rw [Axis.tax,if_pos rfl,value_sub,h.heavy,value_scale,value_squared,h.y]
  linarith only [hh,mul_le_mul_of_nonneg_right he (sq_nonneg u)]
theorem priceI {k : ℚ} (hk : k≤59/1000) : Valid x (simple (a.tax false k)) := by
  apply simple_valid
  have hh:=Curve.light_bound h.sel h.scope.tf h.scope.ce h.split h.pos h.le
  have he : (k : ℝ) ≤ Curve.lightFee u := le_trans (by have H:=rat hk;push_cast at H;exact H) (le_max_left _ _)
  rw [Axis.tax,if_neg (by decide),value_sub,h.light,value_scale,value_squared,h.y]
  linarith only [hh,mul_le_mul_of_nonneg_right he (sq_nonneg u)]

theorem ratioD {k : ℚ} (hk : 1/7≤k) : Valid x (a.ratio true k) := by
  apply two_valid
  intro f t
  have hp := heavy_square h.scope.tf h.scope.ce h.split h.pos h.le
    (by have H:=rat hk;push_cast at H;exact H : (1:ℝ)/7≤k) f t
  simp only [Axis.tax,↓reduceIte,value_sub,value_add,value_scale,value_mul,value_squared,
    h.heavy,h.one,h.y]
  push_cast
  dsimp only at hp
  linarith only [hp]

theorem ratioI {k : ℚ} (hk : 11/10≤k) : Valid x (a.ratio false k) := by
  apply two_valid
  intro f t
  have hp := light_square h.sel h.scope.tf h.scope.ce h.split h.pos h.le
    (by have H:=rat hk;push_cast at H;exact H : (11:ℝ)/10≤k) f t
  simp only [Axis.tax,Bool.false_eq_true,↓reduceIte,value_sub,value_add,value_scale,
    value_mul,value_squared,h.light,h.one,h.y]
  push_cast
  dsimp only at hp
  linarith only [hp]

theorem leftover {k : ℚ} (hk : k≤117/2000) : Valid x (a.leftover k) := by
  apply two_valid
  intro f t
  have hp := left_square h.sel h.scope.tf h.scope.ce h.split h.pos h.le
    (by have H:=rat hk;push_cast at H;exact H : (k:ℝ)≤117/2000) f t
  simp only [Axis.tax,Bool.false_eq_true,↓reduceIte,value_sub,value_add,value_scale,
    value_mul,value_squared,h.light,h.heavy,h.one,h.y]
  push_cast
  linarith only [hp]
end Attached

end Deposit
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.Deposit.Attached.priceD
#print axioms L128.Bound23.Price.Projection.Deposit.Attached.priceI
#print axioms L128.Bound23.Price.Projection.Deposit.Attached.ratioD
#print axioms L128.Bound23.Price.Projection.Deposit.Attached.ratioI
#print axioms L128.Bound23.Price.Projection.Deposit.Attached.leftover
