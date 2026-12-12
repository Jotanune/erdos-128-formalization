import Projection.Deposit.Traces
import Projection.Deposit.Toll
import Projection.Deposit.Marks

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

abbrev Guards := List (Array ℕ)
def universal (a : Axis) : List Form :=
  [simple 1,simple a.u] ++ ((List.range 4).flatMap fun i=>
    [simple (a.u*X (i+1)), simple (a.u*(1-X (i+1)))])
def tests (s : Chart) : List Form :=
  simple (s.face true).outside ::
  ((s.face true).signs ++ (s.face false).signs).map simple
def reserved (weak : Bool) (a : Axis) (f : Face) : List Form :=
  let m:=1-scale 2 f.starred
  let γ:ℚ:=if weak then 3/16 else 4/27
  [simple (a.tax true (21/250)),simple (a.tax false (if weak then 57/1000 else 59/1000)),
   a.ratio true (1/7), a.ratio false (if weak then 9/5 else 11/10),
   a.marked m f.v false,a.marked m f.v true,a.schur m f.v f.c true,
   a.schur m f.v f.c false,a.leftover (if weak then 111/2000 else 117/2000),
   a.quota m f.v f.c true γ,a.quota m f.v f.c false γ]
def plain (a : Axis) : List Form :=
  [simple 1,simple (a.tax true (7*23/3000)), simple (a.tax false (13*23/6000)),
   a.ratio true (11/12),a.ratio false (21/10)]
def checkpoint (s : Chart) (b : Bool) (K : Array ℕ) :=
  simple ((s.imbalance b)*combine s (fun i=>(K[i]?.getD 0:ℚ)/10^9))
def clauses (s : Chart) (b : Bool) (g : Guards) : List Form :=
  if s.sc then
    universal (s.axis b) ++ tests s ++ reserved s.weak (s.axis b) (s.face b)
  else
    plain (s.axis b) ++
    ((List.range 4).map fun j=>(s.axis b).free (s.balance-scale 2 (s.corner b j))) ++
    g.map (checkpoint s b)

def AllValid (x : Assignment) (T : List Form) := ∀ t∈T,Valid x t
variable {x : Assignment}
theorem AllValid.append {A B : List Form} (ha : AllValid x A) (hb : AllValid x B) :
    AllValid x (A++B) := by
  intro t ht
  exact (List.mem_append.mp ht).elim (ha t) (hb t)
theorem AllValid.map {ι : Type} {s : List ι} {f : ι→Form} (h : ∀ i∈s, Valid x (f i)) :
    AllValid x (s.map f) := by
  intro t ht
  obtain ⟨u,hu,rfl⟩:=List.mem_map.mp ht
  exact h u hu
theorem AllValid.get {T : List Form} (h : AllValid x T) (i : ℕ) : Valid x (T[i]?.getD []) := by
  by_cases hi:i<T.length
  · rw [List.getElem?_eq_getElem hi,Option.getD_some]
    exact h _ (List.getElem_mem hi)
  · rw [List.getElem?_eq_none (by omega : T.length ≤ i)]
    intro f
    simp [bilinear]

end Deposit
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.Deposit.AllValid.append
#print axioms L128.Bound23.Price.Projection.Deposit.AllValid.map
#print axioms L128.Bound23.Price.Projection.Deposit.AllValid.get
