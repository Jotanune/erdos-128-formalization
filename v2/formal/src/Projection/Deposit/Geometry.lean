import Projection.Deposit.Axis

namespace L128.Bound23.Price.Projection
open Erdos128 Host Host.Plain Flags
open scoped Classical
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 10000000
set_option maxRecDepth 8192
universe u
variable {V : Type u} {G : SimpleGraph V} {w : V → ℝ}

namespace Deposit

open Universal Universal.Price Curve.Reserve
structure Face where
  size : Poly
  starred : Poly
  p : Poly
  v : Poly
  c : Poly
  outside : Poly

def Face.B (z : Face) := scale 2 (z.size-z.starred)
def Face.signs (z : Face) : List Poly :=
  [scale (1/2) (squared z.size)-z.p,
    scale (2/5) z.size-z.p-scale (1/2) z.outside,z.p,
    C (2/5)-z.starred,z.v,z.p-z.v,scale (1/8) (squared z.B)-z.v,
    z.starred*z.B-z.p+z.v,z.c,z.outside-scale 2 z.c,
    scale (2/5) z.B-z.p-z.v-scale 2 z.c,
    scale (4/5) z.starred-z.p+z.v-z.outside+scale 2 z.c]

structure Realized (x : Assignment) (f : Face) {V : Type u} [Fintype V] (G : SimpleGraph V)
    (w I D Z U : V→ℝ) (u : ℝ) : Prop where
  scope : Scope G w
  size : value x f.size=∑ v,D v
  star : value x f.starred=∑ v,Z v
  p : value x f.p=density G D
  v : value x f.v=density G U
  c : value x f.c=interaction G I U
  outside : value x f.outside=density G w-density G I-density G D
  mark : Mark G w I D Z U u (value x (1-scale 2 f.starred)) (value x (1-scale 2 f.starred)+u)

namespace Realized
variable [Fintype V] {I D Z U : V→ℝ} {x : Assignment} {z : Face} {u : ℝ}
  (h : Realized x z G w I D Z U u)
include h
theorem recognized : value x z.B=value x (1-scale 2 z.starred)+u := by
  rw [Face.B,value_scale,value_sub,h.size,h.mark.split.other,value_sub,value_one,value_scale]
  push_cast;ring

theorem outward : 0≤value x z.outside := by
  rw [h.outside]
  exact (h.scope.signs h.mark).1

theorem allowed (p : Poly) (hp : p∈z.signs) : 0≤value x p := by
  obtain ⟨_,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11⟩:=h.scope.signs h.mark
  rw [←h.recognized] at h6 h7 h10
  simp only [Face.signs,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [value_add,value_sub,value_scale,value_mul,value_squared,value_C,
      h.outside,h.p,h.v,h.c,h.size,h.star] <;> push_cast <;>
    first | assumption | linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11]
end Realized

end Deposit
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.Deposit.Realized.recognized
#print axioms L128.Bound23.Price.Projection.Deposit.Realized.outward
#print axioms L128.Bound23.Price.Projection.Deposit.Realized.allowed
