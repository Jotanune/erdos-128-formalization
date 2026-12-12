import Projection.Linked.mix7d0
import Projection.Linked.mix7d1
import Projection.Linked.mix7d2
import Projection.Grids.ok_full_mix7d
import Projection.Grids.ok_mid_mix7d
import Projection.ProvedD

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
theorem paid_mix7d [Fintype V] (tf : TriangleFree G) (hw : Normalized w)
    {t : ℝ} (ha : 0≤t) (hb : t≤1) :
    0 ≤ expect tf w level9 (fun i=>(panelBlend host_mix7d0 host_mix7d1 host_mix7d2 i).eval t) :=
  Schedule.mix_paid (q:=chartD) (p:=mix7d.total) settledD
    linked_mix7d0 linked_mix7d1 linked_mix7d2 tf hw level9
    (Mixer.safe (p:=mix7d) _ _ G w ok_full_mix7d ok_mid_mix7d ha hb)
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.paid_mix7d
