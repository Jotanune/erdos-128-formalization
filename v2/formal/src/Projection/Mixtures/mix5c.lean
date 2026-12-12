import Projection.Linked.mix5c0
import Projection.Linked.mix5c1
import Projection.Linked.mix5c2
import Projection.Grids.ok_full_mix5c
import Projection.Grids.ok_mid_mix5c
import Projection.ProvedC

namespace L128.Bound23.Price.Projection
open Erdos128 Host Host.Plain Flags
open scoped Classical
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 262144
universe u
variable {V : Type u} {G : SimpleGraph V} {w : V → ℝ}

set_option Elab.async false
theorem paid_mix5c [Fintype V] (tf : TriangleFree G) (hw : Normalized w)
    {t : ℝ} (ha : 0≤t) (hb : t≤1) :
    0 ≤ expect tf w level9 (fun i=>(panelBlend host_mix5c0 host_mix5c1 host_mix5c2 i).eval t) :=
  Schedule.mix_paid (q:=chartC) (p:=mix5c.total) provedC
    linked_mix5c0 linked_mix5c1 linked_mix5c2 tf hw level9
    (Mixer.safe (p:=mix5c) _ _ G w ok_full_mix5c ok_mid_mix5c ha hb)
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.paid_mix5c
