import Projection.Schedule

namespace L128.Bound23.Price.Projection
open Erdos128 Host Host.Plain Flags
open scoped Classical
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
universe u
variable {V : Type u} {G : SimpleGraph V} {w : V → ℝ}


theorem ready {r m : ℕ} (u : Context r m) (b : Directory) (g : Family)
    (ds : List ℕ) (a : Atlas) (s : Array Rotation)
    (hu : u.Valid) (hd : design r m m ds=true) (ht : rotations r m s=true)
    (hc : Confirmed u g ds a s 0 g.size) (hl : b.Audited u 0 b.keys.size)
    (hf : ∀ k<a.symbols.size,b.covers (a.atom k)=true) :
    Schedule.Checked (⟨u,b,g,ds,a,s⟩ : Schedule r m) :=
  ⟨hu,hd,ht,hc,hl,hf⟩

end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.ready
