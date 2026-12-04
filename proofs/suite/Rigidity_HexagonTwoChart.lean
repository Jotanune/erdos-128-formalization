import Rigidity_HexagonFields
import Rigidity_SixLevelTable
import Rigidity_ChvatalInduced
open Finset R3Spectral
namespace SparseHalfSuite.Graphon.Hexagon.Two
open ColourWalk
abbrev Pair := Bool×Bool
abbrev Hub := Bool ⊕ Pair
abbrev Site := Bool ⊕ (Pair ⊕ Hub)
def block (d : Fin 3) (e : Bool):=if e then d+2 else d+1
def height : Hub→Fin 6
  | .inl s=>if s then 3 else 0
  | .inr p=>if p.1 then 2 else 1
def group (d : Fin 3) (h : Hub):=paint d (height h)
def tag (d : Fin 3) : Site→Fin 9
  | .inl s=>representative (index d s)
  | .inr (.inl p)=>side (block d p.1) p.2
  | .inr (.inr h)=>core (group d h)
def share (p : Pair) : Hub→Bool
  | .inl _=>false
  | .inr q=>p==q
def table (d : Fin 3) : Site→Site→Bool
  | .inl s,j=>decide (index d s∈patterns (tag d j))
  | i,.inl s=>decide (index d s∈patterns (tag d i))
  | .inr (.inl p),.inr (.inl q)=>if p.1=q.1 then p.2 != q.2 else decide (completePair (side (block d p.1) p.2) (side (block d q.1) q.2))
  | .inr (.inl p),.inr (.inr h)=>share p h
  | .inr (.inr h),.inr (.inl p)=>share p h
  | .inr (.inr h),.inr (.inr k)=>decide (levelAdj (height h) (height k))
def draw : Fin 12→Site:=![.inl false,.inl true,.inr (.inl (false,false)),.inr (.inl (false,true)),
    .inr (.inl (true,false)),.inr (.inl (true,true)),.inr (.inr (.inl false)),.inr (.inr (.inl true)),
    .inr (.inr (.inr (false,false))),.inr (.inr (.inr (false,true))),.inr (.inr (.inr (true,false))),.inr (.inr (.inr (true,true)))]
def perm : Fin 3→Fin 12→Fin 12:=![![2,4,3,0,8,5,1,10,9,6,7,11],![2,5,3,0,8,4,1,11,9,6,7,10],![3,5,2,0,9,4,1,11,8,6,7,10]]
def chart (d : Fin 3) (i : Fin 12):=draw (perm d i)
def isChart (d : Fin 3):=∀ i j,j∈ChvatalModel.near i ↔ table d (chart d i) (chart d j)=true
instance (d) : Decidable (isChart d):=by unfold isChart;infer_instance
theorem chart₀ : isChart 0:=by decide +kernel
theorem chart₁ : isChart 1:=by decide +kernel
theorem chart₂ : isChart 2:=by decide +kernel
theorem charts (d : Fin 3) : isChart d:=by fin_cases d <;> first | exact chart₀ | exact chart₁ | exact chart₂
theorem between_pairs : ∀ d (p q : Pair),p.1≠q.1 → Disjoint (patterns (side (block d p.1) p.2)) (patterns (side (block d q.1) q.2)) → completePair (side (block d p.1) p.2) (side (block d q.1) q.2) := by decide +kernel
theorem foreign : ∀ d (p : Pair) (h : Hub),block d p.1≠group d h → ¬Disjoint (patterns (side (block d p.1) p.2)) (patterns (core (group d h))) := by decide +kernel
theorem ranks : ∀ (d : Fin 3) (e : Bool) (i : Fin 6),i<4 → paint d i=block d e → i=height (.inr (e,false)) := by decide +kernel
theorem names : ∀ d e s,group d (.inr (e,s))=block d e := by decide +kernel
theorem disjoint_names : ∀ d (p : Pair) h,block d p.1=group d h → ∃ s,h=Sum.inr (p.1,s) := by decide +kernel
end SparseHalfSuite.Graphon.Hexagon.Two
#print axioms SparseHalfSuite.Graphon.Hexagon.Two.chart₀
#print axioms SparseHalfSuite.Graphon.Hexagon.Two.chart₁
#print axioms SparseHalfSuite.Graphon.Hexagon.Two.chart₂
#print axioms SparseHalfSuite.Graphon.Hexagon.Two.charts
#print axioms SparseHalfSuite.Graphon.Hexagon.Two.between_pairs
#print axioms SparseHalfSuite.Graphon.Hexagon.Two.foreign
#print axioms SparseHalfSuite.Graphon.Hexagon.Two.ranks
#print axioms SparseHalfSuite.Graphon.Hexagon.Two.names
#print axioms SparseHalfSuite.Graphon.Hexagon.Two.disjoint_names
