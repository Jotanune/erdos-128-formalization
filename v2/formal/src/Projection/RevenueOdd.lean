import Projection.FaceValues
import Projection.Proofs.paid_lab0
import Projection.Proofs.paid_lab1
import Projection.Proofs.paid_lab2
import Projection.Proofs.paid_flat0
import Projection.Proofs.paid_pin0
import Projection.Proofs.paid_pin1
import Projection.Proofs.paid_pin2
import Projection.Proofs.paid_hinge0
import Projection.Proofs.paid_hinge1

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
open Lanes
theorem bank_good [Fintype V] (tf : TriangleFree G) (hw : Normalized w) (i : ℕ) :
    Affine.Good tf w (unlinkedBank i) := by
  unfold unlinkedBank
  split
  · exact good_lab0 tf hw
  · exact good_lab1 tf hw
  · exact good_lab2 tf hw
  · exact good_flat0 tf hw
  · exact good_pin0 tf hw
  · exact good_pin1 tf hw
  · exact good_pin2 tf hw
  · exact good_hinge0 tf hw
  · exact good_hinge1 tf hw

theorem affine {p : Program} (hp : p∈programs) :
    Paid.{u} p.slab (p.rows.filter (tagged .affine p.slab)) :=
  collected checkAffine (fun tf hw=>bank_good tf hw) hp

theorem odd {p : Program} (hp : p∈programs) :
    Paid.{u} p.slab (p.rows.filter (tagged .odd p.slab)) :=
  collected checkOdd (fun tf hw=>bank_good tf hw) hp
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.bank_good
#print axioms L128.Bound23.Price.Projection.affine
#print axioms L128.Bound23.Price.Projection.odd
