import Density.Cache

/-! A lookup depends only on the graph on the initial positions. Any omitted labelling contributes zero. -/
namespace L128.Density
open Erdos128 Finset L128.Tariff
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192


structure Shelf where
  blocks : Array Seal
  back : Array ℕ

def shelves (n : ℕ) (s : List Seal) : Shelf :=
  ⟨s.toArray,(Array.range n).map (fun i=>(s.map Seal.key).idxOf i)⟩

def Shelf.find (d : Shelf) (k : ℕ) : Option Seal :=
  d.blocks[d.back.getD k d.blocks.size]?

def Shelf.Good (d : Shelf) (six : Bool) : Prop := ∀ b ∈ d.blocks,b.Good six

theorem shelves_good {s : List Seal} {six : Bool} (h : ∀ b ∈ s,b.Good six) (n : ℕ) :
    (shelves n s).Good six := fun b hb=>h b (Array.mem_toArray.mp hb)

def Shelf.pay (d : Shelf) (six : Bool) (k : ℕ) (a c : Tile) : ℤ :=
  match d.find k with
  | none=>0
  | some s=>s.band.total six a c

def Shelf.fetch (d : Shelf) (k : ℕ) (a c : Tile) : Option ℤ :=
  match d.find k with
  | none=>some 0
  | some s=>s.fetch a c

theorem Shelf.Good.find {d : Shelf} {six : Bool} (h : d.Good six) {k : ℕ} {s : Seal}
    (he : d.find k=some s) : s.Good six :=
  h s (Array.mem_of_getElem? he)

theorem Shelf.fetch_sound {d : Shelf} {six : Bool} (h : d.Good six)
    {k : ℕ} {a c : Tile} {z : ℤ} (hz : d.fetch k a c=some z) : z=d.pay six k a c := by
  cases he : d.find k with
  | none => simpa [he,pay] using (show z=0 from by simpa [fetch,he] using hz.symm)
  | some s =>
    simp only [fetch,pay,he] at hz ⊢
    exact Seal.fetch_sound (h.find he) hz

end L128.Density
#print axioms L128.Density.Shelf.fetch_sound
