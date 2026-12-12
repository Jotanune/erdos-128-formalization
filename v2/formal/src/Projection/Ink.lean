import Projection.Blocks
import Projection.Reader
import Projection.Deck

namespace L128.Bound23.Price.Projection
open Erdos128 Host Host.Plain Flags
open scoped Classical
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
universe u
variable {V : Type u} {G : SimpleGraph V} {w : V → ℝ}


def signed (o : ℕ) (xs : Array ℕ) := xs.map fun x:ℕ=>(x:ℤ)-(o:ℤ)

def groups (x y : Array ℤ) : ℕ→ℕ→List (ℕ×ℕ)→List Grid
  | _,_,[]=>[]
  | i,j,(d,r)::ts=>
    let a:=i+d*r
    let b:=j+d*(d+1)/2
    ⟨d,r,x.extract i a,y.extract j b⟩ :: groups x y a b ts

def bindGrids (radix : ℕ) (specification : List (ℕ×ℕ)) (x y : Array ℤ) : Blocks :=
  ⟨radix,(groups x y 0 0 specification).toArray⟩

structure Small where
  kernel : Blocks
  a : Array ℤ
  num : ℕ
  den : ℕ

abbrev Ordinate := ℕ → ℤ
def Small.vector (k : Small) (i : ℕ) := k.a[i]?.getD 0

def stack (f : Ordinate) (xs : Deck) :=
  (xs.map fun p=>f p.1).sum
def edgeSum (f : Ordinate) (xs : Deck) :=
  (xs.map fun p=>if p.2 then f p.1 else 0).sum

theorem stack_cast (f : Ordinate) (xs : Deck) :
    (stack f xs:ℝ)=charges (fun j=>f j) (fun _=>1) xs := by
  simp [stack,charges,Int.cast_sum,List.map_map,Function.comp_def]

theorem edgeSum_cast (f : Ordinate) (xs : Deck) :
    (edgeSum f xs:ℝ)=charges (fun j=>f j) byEdge xs := by
  induction xs with
  | nil=>simp [edgeSum,charges]
  | cons p xs ih=>
    unfold edgeSum charges at *
    simp only [List.map_cons,List.sum_cons,Int.cast_add,ih]
    cases he:p.2 <;> simp [byEdge]

end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.stack_cast
#print axioms L128.Bound23.Price.Projection.edgeSum_cast
