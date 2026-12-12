import Projection.Linked.mix7a0
import Projection.Linked.mix7a1
import Projection.Linked.mix7a2
import Projection.Grids.ok_full_mix7a
import Projection.Grids.ok_mid_mix7a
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
theorem paid_mix7a [Fintype V] (tf : TriangleFree G) (hw : Normalized w)
    {t : ℝ} (ha : 0≤t) (hb : t≤1) :
    0 ≤ expect tf w level9 (fun i=>(panelBlend host_mix7a0 host_mix7a1 host_mix7a2 i).eval t) :=
  Schedule.mix_paid (q:=chartD) (p:=mix7a.total) settledD
    linked_mix7a0 linked_mix7a1 linked_mix7a2 tf hw level9
    (Mixer.safe (p:=mix7a) _ _ G w ok_full_mix7a ok_mid_mix7a ha hb)
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.paid_mix7a
