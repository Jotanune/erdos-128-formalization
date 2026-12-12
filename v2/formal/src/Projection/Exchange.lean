import Projection.PairLaw
import Chambers.Physical

namespace L128.Bound23.Price.Projection
open Erdos128 Host Host.Plain Flags
open scoped Classical
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
universe u
variable {V : Type u} {G : SimpleGraph V} {w : V → ℝ}


open Endpoints Chambers
namespace Sale
def face (a b : Endpoints) : Tile := ⟨a.x,a.y,b.x,b.y,a.e,b.e⟩
def parcel (s : Shape) (a : Endpoints) : Pair := s.pair a.x a.y a.e

theorem flip (s : Shape) (a : Endpoints) (i : Atom) :
    feature s (parcel s a.swap) i=feature s (parcel s a) i := by
  cases i <;> simp only [feature,parcel,Shape.pair,swap] <;> ring

theorem face_value (p : Ticket) {a b u v : Endpoints} (i : ℕ)
    (hs : p.shape.Valid) (hx : u.x<64) (hy : u.y<64) (hz : v.x<64) (hw : v.y<64)
    (hl : a=u ∨ a=u.swap) (hr : b=v ∨ b=v.swap) :
    p.cook.price i (face a b)=p.cook.price i (face u v) := by
  have ha:a.x<64 ∧ a.y<64 := by rcases hl with rfl|rfl; exact ⟨hx,hy⟩; exact ⟨hy,hx⟩
  have hb:b.x<64 ∧ b.y<64 := by rcases hr with rfl|rfl; exact ⟨hz,hw⟩; exact ⟨hw,hz⟩
  have eq (z:Bool) :
      p.base (parcel p.shape a) (parcel p.shape b) z =
      p.base (parcel p.shape u) (parcel p.shape v) z := by
    rcases hl with rfl|rfl <;> rcases hr with rfl|rfl <;> simp only [Ticket.base,flip]
  rw [cooked hs i _ ha.1 ha.2 hb.1 hb.2,cooked hs i _ hx hy hz hw]
  change (p.eval (parcel p.shape a) (parcel p.shape b)).node i=
         (p.eval (parcel p.shape u) (parcel p.shape v)).node i
  simp only [Ticket.eval,eq]

def named (d : ℕ) (u v : ℕ) :=
  face (changeNames d (decode u)) (changeNames d (decode v))

theorem relabel (p : Ticket) (hs : p.shape.Valid) (G : SimpleGraph V)
    (d : ℕ) (x : Fin 5→V) (u v : V×V) (i : ℕ) :
    p.cook.price i (named d (tagC (spell G x (duo u))) (tagC (spell G x (duo v)))) =
    p.cook.price i (sampleFour 5 G (renameRoots d x) u v) := by
  unfold named
  rw [face_value p i hs (reorderMask_lt d _) (reorderMask_lt d _)
      (reorderMask_lt d _) (reorderMask_lt d _) (named_obs G d x u) (named_obs G d x v)]
  simp [face,changeNames,observed,named_draw,sampleFour]
end Sale

end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.Sale.flip
#print axioms L128.Bound23.Price.Projection.Sale.face_value
#print axioms L128.Bound23.Price.Projection.Sale.relabel
