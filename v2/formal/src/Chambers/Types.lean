import Price.Distribution
import Selection.Corollaries

/-! Mask prices for three quota chambers.
A pair signature sees only its two root masks and the internal edge.
The polynomial table is kept independent of its proof of nonnegativity. -/
namespace L128.Bound23.Price.Chambers
open Erdos128 Host Flags
set_option maxHeartbeats 1300000

structure Profile where
  P : ℤ
  U : ℤ
  A : ℤ
  Q : ℤ
  deriving Inhabited

structure Shape where
  west : Bool
  roots : ℕ
  edges : ℕ
  half : ℕ
  index : Array ℕ
  entries : Array Profile
  deriving Inhabited

def Shape.field (s : Shape) : Field := ⟨s.roots,s.edges,1,1,⟨1,0⟩,⟨1,0⟩,.one⟩
def Shape.d (s : Shape) := 2*s.half
def Shape.lo (s : Shape) : ℕ := if s.west then 2617 else 2950
def Shape.gap (s : Shape) : ℕ := if s.west then 333 else 247
def Shape.dim (s : Shape) : ℕ := s.entries.size
def Shape.code (s : Shape) (m : ℕ) := s.index[m]?.getD 0
def Shape.entry (s : Shape) (i : ℕ) : Profile := s.entries[i]?.getD default
def Shape.item (s : Shape) (m : ℕ) := s.entry (s.code m)

inductive Atom
  | mass (i j : ℕ)
  | internal
  | between
  | reserve
  | fresh
  deriving Inhabited

def Shape.value (s : Shape) (v : Profile) : ℕ → ℤ
  | 0 => s.d
  | 1 => s.half-v.P
  | 2 => v.U
  | 3 => v.A
  | 4 => v.Q
  | _ => s.d

structure Pair where
  a : Profile
  b : Profile
  bit : Bool
  deriving Inhabited

def feature (s : Shape) (z : Pair) : Atom → ℤ
  | .mass i j => s.gap * (s.value z.a i*s.value z.b j+s.value z.a j*s.value z.b i)
  | .internal => s.gap * (2*z.bit.toNat*z.a.P*z.b.P)
  | .between => s.gap * (z.bit.toNat*(z.a.P*z.b.U+z.a.U*z.b.P))
  | .reserve => s.gap * (2*z.bit.toNat*z.a.U*z.b.U)
  | .fresh => 2*(s.d:ℤ)^2*(10000*(z.bit.toNat:ℤ)-s.lo)

structure Term where
  a : Atom
  b : Atom
  l : ℤ
  h : ℤ
  deriving Inhabited

structure Ticket where
  shape : Shape
  left : ℕ
  right : ℕ
  table : List Term
  deriving Inhabited

def Ticket.field (f : Ticket) := f.shape.field

structure Price3 where
  x : ℤ
  y : ℤ
  z : ℤ
  deriving Inhabited

def Price3.node (p : Price3) : ℕ → ℤ
  | 0 => p.x
  | 1 => p.y
  | _ => p.z

def Ticket.base (f : Ticket) (u v : Pair) (h : Bool) : ℤ :=
  (f.table.map fun z => (if h then z.h else z.l)*feature f.shape u z.a*feature f.shape v z.b).sum

def Ticket.eval (f : Ticket) (u v : Pair) : Price3 :=
  let X := f.base u v false
  let Y := f.base u v true
  ⟨2*f.left*X, f.right*X+f.left*Y, 2*f.right*Y⟩

def Shape.width (s : Shape) := 2*s.dim*s.dim
def Shape.label (s : Shape) (a b : ℕ) (e : Bool) := s.code a + s.dim*(s.code b+s.dim*e.toNat)
def Shape.pair (s : Shape) (a b : ℕ) (e : Bool) : Pair := ⟨s.item a,s.item b,e⟩

def Shape.unlabel (s : Shape) (j : ℕ) : Pair :=
  ⟨s.entry (j%s.dim), s.entry ((j/s.dim)%s.dim), decide ((j/s.dim)/s.dim = 1)⟩

structure Hot where
  shape : Shape
  grid : Array (Array Price3)
  deriving Inhabited

def Hot.field (f : Hot) := f.shape.field
def Hot.price (f : Hot) (i : ℕ) (t : Tile) : ℤ :=
  let u := f.shape.label t.x t.y t.xy
  let v := f.shape.label t.z t.w t.zw
  let r := f.grid[u]?.getD #[]
  (r[v]?.getD default).node i

def Ticket.cook (f : Ticket) : Hot :=
  ⟨f.shape, Array.ofFn fun i : Fin f.shape.width => Array.ofFn fun j : Fin f.shape.width =>
    f.eval (f.shape.unlabel i) (f.shape.unlabel j)⟩

def Ticket.price (f : Ticket) (n : ℕ) (t : Tile) : ℤ := f.cook.price n t

end L128.Bound23.Price.Chambers
