import Projection.Deposit.Bridge
import Price.Plates

namespace L128.Bound23.Price.Projection
open Erdos128 Host Host.Plain Flags
open scoped Classical
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
universe u
variable {V : Type u} {G : SimpleGraph V} {w : V → ℝ}

namespace Deposit

open Universal Cover

/-- Two endpoint vectors distributed over nonisomorphic eight-site graphs. -/
structure Offer where
  west : Bool
  start : Fork.Row
  finish : Fork.Row
  deriving DecidableEq
def Offer.lo (o : Offer) : ℕ := if o.west then 1840 else 2950
def Offer.hi (o : Offer) : ℕ := if o.west then 2950 else 3197
def Offer.line (o : Offer) : Affine :=
  ⟨fun i=>o.hi*Fork.atI o.start i-o.lo*Fork.atI o.finish i,
   fun i=>10000*(Fork.atI o.finish i-Fork.atI o.start i)⟩

def issue (p : Policy) (q : Flat) :=
  let gen b:=Fork.output Atlas.page p.chart.stamp (q.grid p.chart b)
  Offer.mk p.chart.west (gen false) (gen true)
def honored (p : Policy) (q : Flat) (o : Offer) :=
  q.check p && decide (o=issue p q)
def Good (o : Offer) : Prop :=
  ∀ {V : Type u} [Fintype V] {G : SimpleGraph V} {w : V→ℝ},
    ∀ (tf : TriangleFree G), Normalized w→NoCheapHalf G w (23/1000)→
    (o.lo:ℝ)≤10000*density G w→10000*density G w≤o.hi→
    Affine.Good tf w o.line

theorem confirm (bcl : Selection.Partitions.{u}) {p : Policy} {q : Flat} {o : Offer}
    (hp : (p.passed && p.chart.test)=true)
    (hq : honored p q o=true) : Good.{u} o := by
  simp only [Bool.and_eq_true] at hp
  simp only [honored,Bool.and_eq_true,decide_eq_true_eq] at hq
  obtain ⟨hq,rfl⟩:=hq
  intro V _ G w tf hw ce hlo hhi
  change (p.chart.lo:ℝ)≤10000*density G w at hlo
  change 10000*density G w≤(p.chart.hi:ℝ) at hhi
  change Affine.Good tf w
    (invoice Atlas.page p.chart (q.grid p.chart false) (q.grid p.chart true))
  have hs : p.chart.stamp.test=true := by
    have H:=hp.2
    simp only [Chart.test,Bool.and_eq_true] at H
    exact H.1.1
  apply collected Atlas.complete hs tf hw
  have hh : density G w ≤ 3197/10000 := by
    unfold Chart.hi at hhi
    split at hhi <;> push_cast at hhi <;> linarith only [hhi]
  have scope : Curve.Reserve.Scope G w:=⟨tf,hw,ce,hh⟩
  have hh' : Fork.Context G w (2/5):=
    Fork.Context.derive scope (by norm_num) (by norm_num) (by linarith only [hh])
  intro r hr
  exact Flat.physical hp.1 hq
    (show Rooted p.chart G w r from ⟨hp.2,⟨hh',hs,hr⟩,Curve.selected bcl tf,hlo,hhi⟩)

def storeItems (p : Array ℕ) (u : Array ℤ) : ℕ→List (ℕ×ℕ)→List Basket
| _,[] => []
| i,(j,n)::xs =>
  let cs:=(List.range n).map fun a=>
    Chip.mk (p[i+a]?.getD 0) (u[2*(i+a)]?.getD 0) (u[2*(i+a)+1]?.getD 0)
  ⟨j,cs⟩ :: storeItems p u (i+n) xs

def flat (D : ℕ) (ns : List (ℕ×ℕ)) (p : Array ℕ) (u : Array ℤ) :=
  Flat.mk D (storeItems p u 0 ns)

def transfer (west : Bool) (x : Array ℤ) :=
  Offer.mk west (x.extract 0 410) (x.extract 410 820)

end Deposit
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.Deposit.confirm
