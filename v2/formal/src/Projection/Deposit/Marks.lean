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
namespace Attached
variable {x : Assignment} {a : Axis} [Fintype V] {I D : V→ℝ} {u : ℝ} (h : Attached x a G w I D u)
include h

variable {m v c : Poly} {Z U : V→ℝ}
    (km : Mark G w I D Z U u (value x m) (value x m+u))
    (kv : value x v = density G U) (kc : value x c = interaction G I U)
include km
theorem free : Valid x (a.free m) := by
  apply two_valid
  intro f t
  have hp := h.scope.retained km h.pos (Or.inl rfl) f t 0 0
  simp only [value_scale,value_mul,h.one,h.y,h.hr]
  push_cast
  linarith only [hp]

include kv
theorem retained (alt : Bool) : Valid x (a.marked m v alt) := by
  intro f
  cases alt
  · have hp := h.scope.retained km h.pos (Or.inl rfl) (f 0) (f 1) (f 2) (f 3)
    simp only [bilinear,Axis.marked,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      Bool.false_eq_true,↓reduceIte,value_add,value_scale,value_mul,h.hr,h.y,kv]
    push_cast
    linarith only [hp]
  · have hp := h.scope.retained km h.pos (Or.inr rfl) (f 0) (f 1) (f 2) (f 3)
    simp only [bilinear,Axis.marked,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      ↓reduceIte,value_add,value_scale,value_mul,h.hr,h.y,kv]
    push_cast
    linarith only [hp]

include kc
theorem schur (b : Bool) : Valid x (a.schur m v c b) := by
  apply two_valid
  intro f t
  have hp:=h.scope.schur km h.pos f t
  dsimp only at hp
  cases b <;>
    simp only [Bool.false_eq_true,↓reduceIte,value_add,value_sub,value_scale,value_mul,
      value_squared,h.hr,h.lr,h.y,kv,kc] <;> push_cast <;> linarith only [hp.1,hp.2]

theorem quota (b : Bool) {γ : ℚ} (hg : 4/27 ≤ γ) : Valid x (a.quota m v c b γ) := by
  apply two_valid
  intro f t
  have hv : ((4/27:ℚ):ℝ)≤γ := by exact_mod_cast hg
  push_cast at hv
  have hp:=h.scope.quota_forms km h.pos
    (Or.inr ⟨h.sel,hv⟩) f t
  dsimp only at hp
  cases b <;>
    simp only [Bool.false_eq_true,↓reduceIte,value_add,value_sub,value_scale,value_mul,
      value_squared,h.hr,h.lr,h.h,h.y,kv,kc] <;> push_cast <;> linarith only [hp.1,hp.2]

end Attached

end Deposit
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.Deposit.Attached.free
#print axioms L128.Bound23.Price.Projection.Deposit.Attached.retained
#print axioms L128.Bound23.Price.Projection.Deposit.Attached.schur
#print axioms L128.Bound23.Price.Projection.Deposit.Attached.quota
