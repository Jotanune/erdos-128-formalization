import Std
namespace SparseHalfSuite.PivotCensus

structure Rows where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  e : Nat
  deriving DecidableEq, Repr

def masks := (List.range 32).filter (fun m=>(List.range 5).all
  (fun j=> !(m.testBit j && m.testBit ((j+1)%5))))

def disjoint (a b : Nat) := (a &&& b)==0

def interfaces : List Rows :=
  masks.flatMap (fun a=>(masks.filter (disjoint a)).flatMap (fun b=>
    (masks.filter (disjoint b)).flatMap (fun c=>(masks.filter (disjoint c)).flatMap (fun d=>
      (masks.filter (fun m=>disjoint d m && disjoint a m)).map (fun e=>⟨a,b,c,d,e⟩)))))

theorem admissible (r : Rows) : r∈interfaces ↔
    r.a∈masks ∧ r.b∈masks ∧ disjoint r.a r.b ∧ r.c∈masks ∧ disjoint r.b r.c ∧
    r.d∈masks ∧ disjoint r.c r.d ∧ r.e∈masks ∧ disjoint r.d r.e ∧ disjoint r.a r.e := by
  rcases r with ⟨a,b,c,d,e⟩
  simp only [interfaces,List.mem_flatMap,List.mem_map,List.mem_filter,Bool.and_eq_true,Rows.mk.injEq]
  constructor
  · rintro ⟨p,hp,q,⟨hq,pq⟩,s,⟨hs,qs⟩,v,⟨hv,sv⟩,t,⟨ht,vt,pt⟩,rfl,rfl,rfl,rfl,rfl⟩
    exact ⟨hp,hq,pq,hs,qs,hv,sv,ht,vt,pt⟩
  · rintro ⟨ha,hb,ab,hc,bc,hd,cd,he,de,ae⟩
    exact ⟨a,ha,b,⟨hb,ab⟩,c,⟨hc,bc⟩,d,⟨hd,cd⟩,e,⟨he,de,ae⟩,rfl,rfl,rfl,rfl,rfl⟩

def direction (k i : Nat) : Int :=
  if i=k then 0 else if (i+5-k)%5%2=0 then 1 else -1

def rowDot (m t : Nat) : Int := ((List.range 5).map (fun i=>if m.testBit i then direction t i else 0)).sum

def weight (m : Nat) : Nat := ((List.range 5).filter (fun i=>m.testBit i)).length

def dots : Array (Array Int) := ((List.range 32).map (fun m=>((List.range 5).map (rowDot m)).toArray)).toArray
def sizes : Array Nat := ((List.range 32).map weight).toArray
def indices := List.range 5

def table (D : Array (Array Int)) (W : Array Nat) (r : Rows) : Nat×Nat :=
  let v := #[D[r.a]!,D[r.b]!,D[r.c]!,D[r.d]!,D[r.e]!]
  let mass := W[r.a]!+W[r.b]!+W[r.c]!+W[r.d]!+W[r.e]!
  let bills := indices.map (fun k=>
    let a := v[(k+1)%5]!
    let b := v[(k+2)%5]!
    let c := v[(k+3)%5]!
    let d := v[(k+4)%5]!
    let largest := indices.foldl (fun best j=>max best ((b[j]!+d[j]!)-(a[j]!+c[j]!)).natAbs) 0
    mass-largest)
  (bills.sum,bills.foldl max 0)

def gather (xs : List Nat) (f : Nat→Nat×Nat×Nat) : Nat×Nat×Nat :=
  xs.foldr (fun i (t : Nat×Nat×Nat)=>
    let z := f i
    (t.1+z.1,max t.2.1 z.2.1,max t.2.2 z.2.2)) (0,0,0)

def summary : Nat×Nat×Nat :=
  let D := dots
  let W := sizes
  gather masks (fun a=>gather (masks.filter (disjoint a)) (fun b=>
    gather (masks.filter (disjoint b)) (fun c=>gather (masks.filter (disjoint c)) (fun d=>
      gather (masks.filter (fun m=>disjoint d m && disjoint a m)) (fun e=>
        let v := table D W ⟨a,b,c,d,e⟩
        (1,v.1,v.2))))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem exact_pivots : summary=(25531,20,7) := by native_decide
end SparseHalfSuite.PivotCensus
#print axioms SparseHalfSuite.PivotCensus.admissible
#print axioms SparseHalfSuite.PivotCensus.exact_pivots
