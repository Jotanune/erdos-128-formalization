import Projection.Deposit.Shape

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

structure Chip where
  port : ℕ
  low : ℤ
  high : ℤ

def Chip.endpoint (c : Chip) (b : Bool) : ℤ := if b then c.high else c.low
def sumRow (s : Chart) (b : Bool) : List Chip→Fork.Row
| [] => #[]
| c::cs => Fork.unite s.stamp.n
    (Fork.scale s.stamp.n (c.endpoint b) (profile s c.port).col) (sumRow s b cs)
def sumPay (s : Chart) (b : Bool) : List Chip→Poly
| [] => 0
| c::cs => scale (c.endpoint b) (token s c.port)+sumPay s b cs

structure Basket where
  index : ℕ
  chips : List Chip

def Basket.row (s : Chart) (b : Bool) (x : Basket) : Fork.Outer :=
  ⟨1,(profile s x.index).col,sumRow s b x.chips⟩
def Basket.paper (s : Chart) (b : Bool) (x : Basket) :=
  token s x.index*sumPay s b x.chips
def worth (s : Chart) (b : Bool) (L : List Basket) :=
  cat (L.map (Basket.paper s b))
def valueTable (s : Chart) (b : Bool) (L : List Basket) :=
  Fork.build s.stamp.n s.stamp.n (Fork.material (L.map (Basket.row s b)))

namespace Rooted
variable {s : Chart} [Fintype V] {r : ℕ→V} (h : Rooted s G w r)
include h
theorem single (b : Bool) (cs : List Chip) :
    Fork.eval s.stamp.n (s.stamp.law G w r) (sumRow s b cs)=
    s.cost*value (field s G w r) (sumPay s b cs) := by
  induction cs with
  | nil=>simp [Fork.eval,sumRow,sumPay,Fork.atI,value_zero]
  | cons c cs ih=>
    rw [sumRow,Fork.eval_unite,Fork.eval_scale,h.row,ih,sumPay,value_add,value_scale]
    push_cast;ring

theorem batch (b : Bool) (L : List Basket) :
    Fork.price s.stamp.n (s.stamp.law G w r) (L.map (Basket.row s b))=
    (s.cost:ℝ)^2*value (field s G w r) (worth s b L) := by
  induction L with
  | nil=>simp [Fork.price,worth,value_cat]
  | cons z zs ih=>
    change Fork.Outer.evalAt (Basket.row s b z) s.stamp.n (s.stamp.law G w r)+
      Fork.price s.stamp.n (s.stamp.law G w r) (zs.map (Basket.row s b)) =
      _ *value _ (Basket.paper s b z+worth s b zs)
    simp only [Fork.Outer.evalAt,Basket.row,h.row,h.single,ih,value_add,Basket.paper,value_mul]
    push_cast;ring

theorem total (b : Bool) (L : List Basket) :
    Fork.form s.stamp.n (s.stamp.law G w r) (Fork.atM (valueTable s b L))=
    2*(s.cost:ℝ)^2*value (field s G w r) (worth s b L) := by
  have he:Fork.form s.stamp.n (s.stamp.law G w r) (Fork.atM (valueTable s b L))=
      Fork.form s.stamp.n (s.stamp.law G w r) (Fork.material (L.map (Basket.row s b))) :=
    Fork.form_congr (fun _ hi _ hj=>Fork.at_build _ hi hj)
  rw [he,Fork.form_price,h.batch,mul_assoc]
end Rooted

end Deposit
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.Deposit.Rooted.single
#print axioms L128.Bound23.Price.Projection.Deposit.Rooted.batch
#print axioms L128.Bound23.Price.Projection.Deposit.Rooted.total
