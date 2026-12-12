import Projection.Coupon

namespace L128.Bound23.Price.Projection
open Erdos128 Host Host.Plain Flags
open scoped Classical
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
universe u
variable {V : Type u} {G : SimpleGraph V} {w : V → ℝ}


open Universal Cover Lanes

variable [Fintype V] {s : Slab} {x : Lanes.Term} {m : Mechanism}
    {pool : ℕ→Affine} {make : Slab→Lanes.Term→Coupon}
theorem sum_unlinked {a b : Ordinate} (tf : TriangleFree G)
    (ha : 0 ≤ expect tf w level9 (fun i=>(a i:ℝ)))
    (hb : 0 ≤ expect tf w level9 (fun i=>(b i:ℝ))) :
    0 ≤ expect tf w level9 (fun i=>((a i+b i:ℤ):ℝ)) := by
  simp only [Int.cast_add,expect_add]
  exact add_nonneg ha hb

def matchesAll (m : Mechanism) (pool : ℕ→Affine) (make : Slab→Lanes.Term→Coupon) :=
  checks m (fun s x=>(make s x).tests pool s x)

theorem collected (h : matchesAll m pool make=true)
    (ho : ∀ {V : Type u} [Fintype V] {G : SimpleGraph V} {w : V→ℝ},
      ∀ (tf : TriangleFree G) (_hw : Normalized w) (i : ℕ),Affine.Good tf w (pool i))
    {p : Program} (hp : p∈programs) : Paid.{u} p.slab (p.rows.filter (tagged m p.slab)) := by
  intro V _ G w tf hw _ hr x hx
  exact Coupon.paid tf hw hr (ho tf hw) (extracted h hp hx)

end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.sum_unlinked
#print axioms L128.Bound23.Price.Projection.collected
