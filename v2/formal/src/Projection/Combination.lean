import Projection.Market

namespace L128.Bound23.Price.Projection
open Erdos128 Host Host.Plain Flags
open scoped Classical
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
universe u
variable {V : Type u} {G : SimpleGraph V} {w : V → ℝ}


open Hinge

def faceCharge (b : Directory) (p : Portfolio) (t : ℝ) : Fee :=
  fun i a c e=>(p i (b.tag a) (b.tag c) e).eval t

def rateFace (b : Directory) (p : Portfolio) (k : ℕ) :=
  atFace b (collect p k)

def panelBlend (x y z : Ordinate) (i : ℕ) : Blend := ⟨x i,y i,z i⟩

namespace Schedule
variable {r m : ℕ} {q : Schedule r m} {p : Portfolio} {x y z : Ordinate} {t : ℝ}

theorem splinter (d : Schedule r m) (G : SimpleGraph V) (w : V→ℝ) [Fintype V]
    (p : Portfolio) (t : ℝ) :
    let mean:=(fun f:Fee=>lawMean (iid w (r+(m+m))) (invoice r m d.ctx.T d.ctx.dec G f))
    mean (faceCharge d.table p t) =
       (1-t)^2*mean (rateFace d.table p 0) +
       2*t*(1-t)*mean (rateFace d.table p 1) +
       t^2*mean (rateFace d.table p 2) := by
  dsimp only
  rw [←lawMean_smul,←lawMean_smul,←lawMean_smul,←lawMean_add,←lawMean_add]
  congr 1
  funext g
  simp [invoice,applyAt,faceCharge,rateFace,atFace,collect,Blend.eval]
  split_ifs <;> ring

theorem mix_paid [Fintype V] (ht : q.Checked)
    (hx : q.Linked (collect p 0) x) (hy : q.Linked (collect p 1) y)
    (hz : q.Linked (collect p 2) z)
    (tf : TriangleFree G) (hw : Normalized w)
    (hc : Complete.{u} (r+(m+m)) q.graphList)
    (hs : Safe r m q.ctx.T G w (faceCharge q.table p t)) :
    0 ≤ expect tf w hc (fun i=>(panelBlend x y z i).eval t) := by
  have hn:=safe_invoice hw hs q.ctx.dec
  have hm:=splinter q G w p t
  dsimp only at hm
  rw [hm] at hn
  simp only [panelBlend,Blend.eval,expect_add,expect_mul]
  rw [hx.mean ht tf,hy.mean ht tf,hz.mean ht tf]
  unfold rateFace at hn
  have e:=mul_nonneg (Nat.cast_nonneg (α:=ℝ) (r+(m+m)).factorial) hn
  linarith only [e]
end Schedule

namespace Hinge.Market
open Universal Curve.Reserve
variable {p : Market} {r : ℕ} {I : Band} {q : Schedule r 1}
  {x y z : Ordinate} {t : ℝ}
variable [Fintype V]
theorem direct (bcl : Selection.Partitions.{u}) (s : Scope G w)
    (hc : Complete.{u} (r+(1+1)) q.graphList) (ht : q.Checked)
    (he : q.table.tag=id) (h : p.Sound r I 0 p.terms.size)
    (hx : q.Linked (collect p.total 0) x)
    (hr : window I 0 (density G w)) :
    0 ≤ expect s.tf w hc (fun i=>(x i:ℝ)) := by
  apply hx.positive ht s.tf s.hw hc
  have eq : atFace q.table (collect p.total 0)=interpolate p.total 0 := by
    funext j a b e
    simp [atFace,he,interpolate,collect,Blend.eval]
  rw [eq]
  exact paid bcl s h hr (fun _=>rfl) _

theorem full (bcl : Selection.Partitions.{u}) (s : Scope G w)
    (hc : Complete.{u} (r+(1+1)) q.graphList) (ht : q.Checked)
    (he : q.table.tag=id) (h : p.Sound r I 0 p.terms.size)
    (hx : q.Linked (collect p.total 0) x)
    (hy : q.Linked (collect p.total 1) y)
    (hz : q.Linked (collect p.total 2) z)
    (hr : window I t (density G w)) (hf : p.fixed=false) :
    0 ≤ expect s.tf w hc (fun i=>(panelBlend x y z i).eval t) := by
  apply Schedule.mix_paid ht hx hy hz s.tf s.hw hc
  have eq : faceCharge q.table p.total t=interpolate p.total t := by
    funext j a b e
    simp [faceCharge,he,interpolate]
  rw [eq]
  exact paid bcl s h hr (by simp [hf]) _
end Hinge.Market

end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.Schedule.splinter
#print axioms L128.Bound23.Price.Projection.Schedule.mix_paid
#print axioms L128.Bound23.Price.Projection.Hinge.Market.direct
#print axioms L128.Bound23.Price.Projection.Hinge.Market.full
