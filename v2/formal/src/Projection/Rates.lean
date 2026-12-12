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


variable {r m : ℕ}

/-- Checking zero prices by whole root classes is useful when the largest
    automorphism groups occur on types whose price vanishes. -/
def silent (on : ℕ → Bool) (q : Tariff) :=
  ∀ h,on h=false→∀ a b e,q h a b e=0

theorem amount_zero {on : ℕ→Bool} {q : Tariff} (ht : silent on q)
    (u : Context r m) (b : Directory) (p : Packet) (h : on p.h=false) :
    owed u b q p=0 := by
  simp [owed,ht _ h]

namespace Schedule
def sparse (d : Schedule r m) (on : ℕ→Bool) (q : Tariff) (P : Ordinate) (l t : ℕ) :=
  each (t-l) fun j=>let k:=l+j; let p:=d.layout.atom k
                    P k == if on p.h then owed d.ctx d.table q p else 0

theorem sparsed {d : Schedule r m} {on : ℕ→Bool} {q : Tariff} {P : Ordinate} {l t : ℕ}
    (ht : silent on q) (h : d.sparse on q P l t=true) : d.Rates q P l t := by
  intro i hl hu
  have he:=each_iff.mp h (i-l) (by omega)
  rw [Nat.add_sub_of_le hl] at he
  rw [beq_iff_eq.mp he]
  cases e:on (d.layout.atom i).h
  · exact (amount_zero ht d.ctx d.table _ e).symm
  · rfl
end Schedule

def integerAt (a : Array ℤ) (i : ℕ) := a[i]?.getD 0

structure SquareCard where
  kernel : Blocks
  scale : Array ℕ
  width : ℕ
  locations : Array ℕ
namespace SquareCard
def id (c : SquareCard) (h a : ℕ) := c.locations[h*c.width+a]?.getD 0
def rate (c : SquareCard) (h : ℕ) := c.scale[h]?.getD 0
def active (c : SquareCard) (h : ℕ) := decide (0<c.rate h)
def charge (c : SquareCard) : Tariff :=
  fun h a b _=>(c.rate h:ℤ)*c.kernel.cost (c.id h a) (c.id h b)
theorem quiet (c : SquareCard) : silent c.active c.charge := by
  intro h he a b e
  have hz : c.rate h=0 := by
    simp only [active,decide_eq_false_iff_not] at he
    omega
  simp [charge,hz]

variable {c : SquareCard} {q : Schedule r m} {A : Ordinate}
theorem safe [Fintype V] (d : Schedule r m) (G : SimpleGraph V) (w : V→ℝ)
    (h : c.kernel.Marked 0 c.kernel.grids.size) :
    Safe r m d.ctx.T G w (atFace d.table c.charge) := by
  simpa only [Safe,atFace,charge,Int.cast_mul,Int.cast_natCast] using
    square_invoice r m d.ctx.T G w h c.rate (fun i a=>c.id i (d.table.tag a))

theorem positive [Fintype V] (h : c.kernel.Marked 0 c.kernel.grids.size)
    (hd : q.Checked) (hp : q.Linked c.charge A)
    (tf : TriangleFree G) (hw : Normalized w) (hc : Complete.{u} (r+(m+m)) q.graphList) :
    0 ≤ expect tf w hc (fun i=>(A i:ℝ)) :=
  hp.positive hd tf hw hc (safe (c:=c) q G w h)
end SquareCard

end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.amount_zero
#print axioms L128.Bound23.Price.Projection.Schedule.sparsed
#print axioms L128.Bound23.Price.Projection.SquareCard.quiet
#print axioms L128.Bound23.Price.Projection.SquareCard.safe
#print axioms L128.Bound23.Price.Projection.SquareCard.positive
