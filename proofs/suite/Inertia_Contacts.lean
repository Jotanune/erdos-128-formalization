import Std
namespace SparseHalfSuite.Contacts

/-- The inverse is stored with denominator two. The base adjacency rows are bit masks. -/
structure Block where
  rows : List Nat
  doubledInverse : List (List Int)
  deriving Repr

def rowSum (weights : List Int) (s : Nat) : Int :=
  ((List.range weights.length).map fun i=>if s.testBit i then weights[i]! else 0).sum

def bil (b : Block) (s t : Nat) : Int :=
  rowSum (b.doubledInverse.map fun row=>rowSum row t) s

def independent (b : Block) (s : Nat) : Bool :=
  (List.range b.rows.length).all fun i=> !s.testBit i || s &&& b.rows[i]! == 0

def newMasks (b : Block) : List Nat :=
  (List.range (2^b.rows.length)).filter fun s=>
    s != 0 && independent b s && !b.rows.contains s && bil b s s ≤ 0

def compatible (b : Block) (s t : Nat) : Bool :=
  let v := bil b s t
  let bound := bil b s s * bil b t t
  v*v ≤ bound || (s &&& t == 0 && (2-v)*(2-v) ≤ bound)

def pairs (b : Block) (ms : List Nat) : List (Nat × Nat) :=
  ms.flatMap fun s=>(ms.filter (fun t=>s<t && compatible b s t)).map (fun t=>(s,t))

def squareInverse (b : Block) : Bool :=
  let n := b.rows.length
  b.doubledInverse.length == n && b.doubledInverse.all (fun r=>r.length == n) &&
  (List.range n).all (fun i=>(List.range n).all fun j=>
    let col := b.doubledInverse.map fun r=>r[j]!
    rowSum col b.rows[i]! == if i=j then 2 else 0)

/-- Include and exclude the leading vertex; pairs are checked when the leading
vertex is included. Sorting fixes the representation of an unordered edge. -/
def cliques (es : List (Nat × Nat)) : List Nat → List (List Nat)
  | [] => [[]]
  | x::xs =>
    let tails := cliques es xs
    tails ++ (tails.filter (fun c=>c.all (fun y=>es.contains (x,y)))).map (x::·)

theorem clique_enumeration {es : List (Nat × Nat)} {ms c : List Nat} (sub : c.Sublist ms)
    (pairwise : c.Pairwise fun i j=>(i,j)∈es) : c ∈ cliques es ms := by
  induction sub with
  | slnil => simp [cliques]
  | cons a _ ih => exact List.mem_append_left _ (ih pairwise)
  | cons₂ a _ ih =>
    apply List.mem_append_right
    apply List.mem_map.mpr
    refine ⟨_,List.mem_filter.mpr ⟨ih (List.pairwise_cons.mp pairwise).2,?_⟩,rfl⟩
    simpa using (List.pairwise_cons.mp pairwise).1

def maxClique (es : List (Nat × Nat)) (ms : List Nat) : Nat :=
  ((cliques es ms).map List.length).foldr max 0

theorem size_bound {es : List (Nat × Nat)} {ms c : List Nat} (sub : c.Sublist ms)
    (pw : c.Pairwise fun i j=>(i,j)∈es) : c.length ≤ maxClique es ms := by
  have mem := List.mem_map_of_mem (f:=List.length) (clique_enumeration sub pw)
  have bound {x : Nat} {xs : List Nat} (hx : x∈xs) : x≤xs.foldr max 0 := by
    induction xs with
    | nil => simp at hx
    | cons a as ih =>
      rcases List.mem_cons.mp hx with rfl|h
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)
  exact bound mem
end SparseHalfSuite.Contacts
#print axioms SparseHalfSuite.Contacts.clique_enumeration
#print axioms SparseHalfSuite.Contacts.size_bound
