import Projection.Promissory
import Projection.ChartC

namespace L128.Bound23.Price.Projection
open Erdos128 Host Host.Plain Flags
open scoped Classical
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option maxRecDepth 262144
universe u
variable {V : Type u} {G : SimpleGraph V} {w : V → ℝ}


open Universal Hinge
namespace Sale
abbrev Ledger := Array (List Entry)
abbrev Requests := Array (List Request)
def store (p : Requests) : Ledger := p.map (List.map prepare)
def batch (k : Ledger) (h : ℕ) := k[h]?.getD []
def active (k : Ledger) (h : ℕ) := !(batch k h).isEmpty
def spend (x y : ℕ) : List Entry→Blend
| [] => Blend.zero
| a::zs => (charge a x y).add (spend x y zs)
def total (k : Ledger) : Portfolio := fun h a b _=>spend a b (batch k h)

theorem quiet (k : Ledger) (j : ℕ) : silent (active k) (collect (total k) j) := by
  intro i hi a b e
  have he:batch k i=[] := by
    unfold active at hi
    cases t:batch k i <;> simp [t] at *
  simp [collect,total,he,spend,Blend.zero]

theorem settle [Fintype V] (bcl : Selection.Partitions.{u}) (tf : TriangleFree G)
    (hw : Normalized w) (ce : NoCheapHalf G w (23/1000))
    (hr : During (density G w)) (a : Fin 5→V) (k : List Request) :
    Yields G w a (fun x y=>spend x y (k.map prepare)) := by
  induction k with
  | nil=>simp [Yields,spend,Blend.zero_eval,lawMean]
  | cons h t ih=>
    have h₀:=demand bcl tf hw ce hr a h
    simp only [Yields,List.map_cons,spend,Blend.add_eval,lawMean_add]
    exact add_nonneg h₀ ih

theorem secure [Fintype V] (bcl : Selection.Partitions.{u}) (tf : TriangleFree G)
    (hw : Normalized w) (ce : NoCheapHalf G w (23/1000))
    (hr : During (density G w)) (p : Requests) :
    Safe 5 2 chartC.ctx.T G w (faceCharge chartC.table (total (store p)) (time (density G w))) := by
  intro h a _
  have hx : batch (store p) h = (p[h]?.getD []).map prepare := by
    simp only [batch,store,Array.getElem?_map]
    cases p[h]? <;> rfl
  have ht:chartC.table.tag=tagC := rfl
  simp only [faceCharge,total,ht,hx]
  exact settle bcl tf hw ce hr a _
end Sale

end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.Sale.quiet
#print axioms L128.Bound23.Price.Projection.Sale.settle
#print axioms L128.Bound23.Price.Projection.Sale.secure
