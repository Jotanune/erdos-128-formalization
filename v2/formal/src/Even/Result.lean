import Even.CheckPrices
import Even.HostResults

namespace L128.Bound23.Lanes
open Erdos128 Host Universal Universal.Terminal Cover Even

/-- All 672 Gram summands of the six concrete duals. This is the
signed sum at every graph and active density, with no row hypothesis. -/
theorem gram_prices {V : Type*} [Fintype V] {G : SimpleGraph V} {w : V → ℝ}
    (tf : TriangleFree G) (hw : Normalized w)
    {p : Program} (hp : p ∈ programs) (hr : Holds p.slab.active (density G w)) :
    0 ≤ ((p.rows.filter (fun x => x.group == 3)).map (valueAt p.slab tf w)).sum := by
  have hh : p.slab ∈ slabs := by rw [← same_slabs]; exact List.mem_map_of_mem hp
  obtain ⟨start,he⟩ := all_prices hp
  exact component_positive tf hw (all_certified hh) hr valid0 valid2 valid4 valid6
    perms_ok checked_hosts (start:=start) he

end L128.Bound23.Lanes
#print axioms L128.Bound23.Lanes.gram_prices
