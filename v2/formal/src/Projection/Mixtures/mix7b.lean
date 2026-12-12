import Projection.Linked.mix7b0
import Projection.Linked.mix7b1
import Projection.Linked.mix7b2
import Projection.Grids.ok_full_mix7b
import Projection.Grids.ok_mid_mix7b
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
theorem paid_mix7b [Fintype V] (tf : TriangleFree G) (hw : Normalized w)
    {t : ℝ} (ha : 0≤t) (hb : t≤1) :
    0 ≤ expect tf w level9 (fun i=>(panelBlend host_mix7b0 host_mix7b1 host_mix7b2 i).eval t) :=
  Schedule.mix_paid (q:=chartD) (p:=mix7b.total) settledD
    linked_mix7b0 linked_mix7b1 linked_mix7b2 tf hw level9
    (Mixer.safe (p:=mix7b) _ _ G w ok_full_mix7b ok_mid_mix7b ha hb)
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.paid_mix7b
