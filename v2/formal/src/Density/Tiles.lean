import Density.Valid

/-! Exchange of the two product arguments is permitted separately in each pair. The two orientations of the mixed term contribute with equal weight. -/
namespace L128.Density
open Erdos128 Finset L128.Tariff
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192


structure Tile where
  e : Bool
  i : ℕ
  j : ℕ
  deriving DecidableEq, Inhabited

def Tile.flipped (a : Tile) : Tile := ⟨a.e,a.j,a.i⟩
def Tile.canon (a : Tile) : Tile := if a.i≤a.j then a else a.flipped
def Tile.index (a : Tile) : ℕ := a.e.toNat + 2*(a.i+64*a.j)
def Tile.empty : Tile := ⟨false,0,0⟩

theorem Price.flipB (b : Price) (e : Bool) (x y : Cell) :
    b.B e x y=b.B e y x := by unfold B; ring

theorem Price.flipC (b : Price) (e : Bool) (x y : Cell) :
    b.C e x y=b.C e y x := by unfold C; ring

theorem Price.flipH (b : Price) (e : Bool) (x y : Cell) :
    b.H e x y=b.H e y x := by
  unfold H
  rw [mul_comm x.v y.v]
  ring

theorem Policy.flip4 {b : Policy} {a c : Tile} :
    b.four a.e a.i a.j c.i c.j=b.four a.e a.j a.i c.i c.j := by
  unfold four
  simp only [Price.flipB b.price a.e (b.read a.i) (b.read a.j),
    Price.flipC b.price a.e (b.read a.i) (b.read a.j),
    Price.flipH b.price a.e (b.read a.i) (b.read a.j)]

theorem Policy.flip4_tail {b : Policy} {a c : Tile} :
    b.four a.e a.i a.j c.i c.j=b.four a.e a.i a.j c.j c.i := by
  unfold four
  ring

def Policy.reading (b : Policy) (six : Bool) (a c : Tile) : ℤ :=
  if six then b.scale.raise (b.six a.e a.i a.j)
  else b.scale.raise (b.four a.e a.i a.j c.i c.j)

theorem Policy.canon (b : Policy) (six : Bool) (a c : Tile) :
    b.reading six a.canon c.canon=b.reading six a c := by
  have H (d : Tile) : b.reading six a.canon d=b.reading six a d := by
    unfold Tile.canon
    split
    · rfl
    cases six
    · exact congrArg b.scale.raise (Policy.flip4 (b:=b) (a:=a) (c:=d)).symm
    · exact congrArg b.scale.raise (Price.flipB _ _ _ _)
  rw [H]
  unfold Tile.canon
  split
  · rfl
  cases six
  · exact congrArg b.scale.raise (Policy.flip4_tail (b:=b) (a:=a) (c:=c)).symm
  · rfl

structure Band where
  low : Scale
  high : Scale
  policies : List Policy

def Band.valid (b : Band) : Bool :=
  b.policies.all Policy.valid && decide (0 < b.low.n ∧ 0 < b.high.n)

def Band.limit (b : Band) (six : Bool) (e : Bool) : ℤ :=
  if six then b.low.raise (Density.limit true e)+b.high.raise (Density.limit false e)
  else 0

def due : List Policy → Bool → Tile → Tile → ℤ
  | [],_,_,_=>0
  | b::t,six,a,c=>b.reading six a c + due t six a c

def Band.total (b : Band) (six : Bool) (a c : Tile) : ℤ :=
  b.limit six a.e + due b.policies six a c

theorem Band.canon (b : Band) (six : Bool) (a c : Tile) :
    b.total six a.canon c.canon=b.total six a c := by
  have H (t : List Policy) : due t six a.canon c.canon=due t six a c := by
    induction t with
    | nil => rfl
    | cons h t ih => rw [due,due,ih,Policy.canon]
  have E : a.canon.e=a.e := by unfold Tile.canon; split <;> rfl
  rw [total,total,H,E]

end L128.Density
#print axioms L128.Density.Policy.canon
#print axioms L128.Density.Band.canon
